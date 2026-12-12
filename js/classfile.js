/* Unjar — JVM class file parser, descriptor utilities and disassembler.
 * Handles class files from Java 1.0 through Java 25+ (major 45..69+). */
(function (root) {
  'use strict';

  const ACC = {
    PUBLIC: 0x1, PRIVATE: 0x2, PROTECTED: 0x4, STATIC: 0x8, FINAL: 0x10, SYNCHRONIZED: 0x20, SUPER: 0x20,
    VOLATILE: 0x40, BRIDGE: 0x40, TRANSIENT: 0x80, VARARGS: 0x80, NATIVE: 0x100, INTERFACE: 0x200,
    ABSTRACT: 0x400, STRICT: 0x800, SYNTHETIC: 0x1000, ANNOTATION: 0x2000, ENUM: 0x4000, MODULE: 0x8000
  };

  const JAVA_VERSIONS = { 45: '1.1', 46: '1.2', 47: '1.3', 48: '1.4', 49: '5', 50: '6', 51: '7', 52: '8' };
  function javaVersion(major) { return JAVA_VERSIONS[major] || (major >= 53 ? String(major - 44) : '?'); }

  // Modified UTF-8 decoding (JVMS 4.4.7)
  function mutf8(b, off, len) {
    let s = '', i = off, end = off + len;
    let ascii = true;
    for (let k = off; k < end; k++) if (b[k] & 0x80 || b[k] === 0) { ascii = false; break; }
    if (ascii) {
      for (; i < end; i += 4096) s += String.fromCharCode.apply(null, b.subarray(i, Math.min(end, i + 4096)));
      return s;
    }
    const out = [];
    while (i < end) {
      const c = b[i];
      if (c < 0x80) { out.push(c); i++; }
      else if ((c & 0xe0) === 0xc0) { out.push(((c & 0x1f) << 6) | (b[i + 1] & 0x3f)); i += 2; }
      else if ((c & 0xf0) === 0xe0) { out.push(((c & 0x0f) << 12) | ((b[i + 1] & 0x3f) << 6) | (b[i + 2] & 0x3f)); i += 3; }
      else { out.push(0xfffd); i++; }
      if (out.length >= 8192) { s += String.fromCharCode.apply(null, out); out.length = 0; }
    }
    return s + String.fromCharCode.apply(null, out);
  }

  class Reader {
    constructor(b) { this.b = b; this.p = 0; this.dv = new DataView(b.buffer, b.byteOffset, b.byteLength); }
    u1() { if (this.p >= this.b.length) throw new Error('Unexpected end of class file'); return this.b[this.p++]; }
    u2() { const v = this.dv.getUint16(this.p); this.p += 2; return v; }
    u4() { const v = this.dv.getUint32(this.p); this.p += 4; return v; }
    s4() { const v = this.dv.getInt32(this.p); this.p += 4; return v; }
    bytes(n) { if (this.p + n > this.b.length) throw new Error('Unexpected end of class file'); const r = this.b.subarray(this.p, this.p + n); this.p += n; return r; }
  }

  const CP_TAGS = { 1: 'Utf8', 3: 'Integer', 4: 'Float', 5: 'Long', 6: 'Double', 7: 'Class', 8: 'String', 9: 'Fieldref', 10: 'Methodref', 11: 'InterfaceMethodref', 12: 'NameAndType', 15: 'MethodHandle', 16: 'MethodType', 17: 'Dynamic', 18: 'InvokeDynamic', 19: 'Module', 20: 'Package' };

  function parse(bytes) {
    const r = new Reader(bytes);
    const magic = r.u4();
    if (magic !== 0xcafebabe) throw new Error('Not a class file (bad magic 0x' + magic.toString(16) + ')');
    const minor = r.u2(), major = r.u2();
    const cpCount = r.u2();
    const cp = new Array(cpCount);
    for (let i = 1; i < cpCount; i++) {
      const tag = r.u1();
      switch (tag) {
        case 1: { const len = r.u2(); const off = r.p; r.bytes(len); cp[i] = { tag, v: mutf8(bytes, off, len) }; break; }
        case 3: cp[i] = { tag, v: r.s4() }; break;
        case 4: { const v = r.dv.getFloat32(r.p); r.p += 4; cp[i] = { tag, v }; break; }
        case 5: { const v = r.dv.getBigInt64(r.p); r.p += 8; cp[i] = { tag, v }; i++; break; }
        case 6: { const v = r.dv.getFloat64(r.p); r.p += 8; cp[i] = { tag, v }; i++; break; }
        case 7: case 8: case 16: case 19: case 20: cp[i] = { tag, a: r.u2() }; break;
        case 9: case 10: case 11: case 12: case 17: case 18: cp[i] = { tag, a: r.u2(), b: r.u2() }; break;
        case 15: cp[i] = { tag, kind: r.u1(), a: r.u2() }; break;
        default: throw new Error('Bad constant pool tag ' + tag + ' at index ' + i);
      }
    }
    const utf = i => (cp[i] && cp[i].tag === 1) ? cp[i].v : null;
    const cls = i => (cp[i] && cp[i].tag === 7) ? utf(cp[i].a) : null;
    const nat = i => { const e = cp[i]; return e ? { name: utf(e.a), desc: utf(e.b) } : { name: '?', desc: '?' }; };
    // Resolve refs
    for (let i = 1; i < cpCount; i++) {
      const e = cp[i]; if (!e) continue;
      if (e.tag === 9 || e.tag === 10 || e.tag === 11) { const n = nat(e.b); e.owner = cls(e.a); e.name = n.name; e.desc = n.desc; }
      else if (e.tag === 7) e.name = utf(e.a);
      else if (e.tag === 8) e.v = utf(e.a);
      else if (e.tag === 16) e.desc = utf(e.a);
      else if (e.tag === 17 || e.tag === 18) { const n = nat(e.b); e.bsm = e.a; e.name = n.name; e.desc = n.desc; }
    }
    for (let i = 1; i < cpCount; i++) { const e = cp[i]; if (e && e.tag === 15) e.ref = cp[e.a]; }

    const access = r.u2();
    const thisName = cls(r.u2());
    const superIdx = r.u2();
    const superName = superIdx ? cls(superIdx) : null;
    const ifCount = r.u2(); const interfaces = [];
    for (let i = 0; i < ifCount; i++) interfaces.push(cls(r.u2()));
    const readMembers = () => {
      const n = r.u2(); const list = [];
      for (let i = 0; i < n; i++) {
        const m = { access: r.u2(), name: utf(r.u2()), desc: utf(r.u2()) };
        m.attrs = readAttrs(r, cp, utf, cls, m);
        list.push(m);
      }
      return list;
    };
    const fields = readMembers();
    const methods = readMembers();
    const cf = { minor, major, cp, access, name: thisName, superName, interfaces, fields, methods, size: bytes.length };
    cf.attrs = readAttrs(r, cp, utf, cls, cf);
    if (r.p < bytes.length) cf.trailing = bytes.length - r.p;
    return cf;
  }

  function readAttrs(r, cp, utf, cls, owner) {
    const n = r.u2(); const attrs = {};
    for (let i = 0; i < n; i++) {
      const name = utf(r.u2()); const len = r.u4(); const start = r.p;
      const end = start + len;
      try {
        switch (name) {
          case 'Code': {
            const maxStack = r.u2(), maxLocals = r.u2(); const clen = r.u4();
            const code = r.bytes(clen);
            const elen = r.u2(); const exc = [];
            for (let k = 0; k < elen; k++) { const s = r.u2(), e = r.u2(), h = r.u2(), t = r.u2(); exc.push({ start: s, end: e, handler: h, type: t ? cls(t) : null }); }
            const sub = readAttrs(r, cp, utf, cls, {});
            owner.code = { maxStack, maxLocals, code, exc, attrs: sub };
            break;
          }
          case 'LocalVariableTable': case 'LocalVariableTypeTable': {
            const k = r.u2(); const list = [];
            for (let j = 0; j < k; j++) list.push({ start: r.u2(), len: r.u2(), name: utf(r.u2()), desc: utf(r.u2()), index: r.u2() });
            attrs[name] = list; break;
          }
          case 'LineNumberTable': { const k = r.u2(); const list = []; for (let j = 0; j < k; j++) list.push({ pc: r.u2(), line: r.u2() }); attrs[name] = list; break; }
          case 'SourceFile': case 'Signature': attrs[name] = utf(r.u2()); break;
          case 'ConstantValue': attrs[name] = r.u2(); break;
          case 'Exceptions': { const k = r.u2(); const l = []; for (let j = 0; j < k; j++) l.push(cls(r.u2())); attrs[name] = l; break; }
          case 'BootstrapMethods': {
            const k = r.u2(); const l = [];
            for (let j = 0; j < k; j++) { const ref = r.u2(); const na = r.u2(); const args = []; for (let q = 0; q < na; q++) args.push(r.u2()); l.push({ ref, args }); }
            attrs[name] = l; break;
          }
          case 'InnerClasses': {
            const k = r.u2(); const l = [];
            for (let j = 0; j < k; j++) { const ic = r.u2(), oc = r.u2(), nm = r.u2(), fl = r.u2(); l.push({ inner: cls(ic), outer: oc ? cls(oc) : null, name: nm ? utf(nm) : null, access: fl }); }
            attrs[name] = l; break;
          }
          case 'RuntimeVisibleAnnotations': case 'RuntimeInvisibleAnnotations': {
            const k = r.u2(); const l = []; for (let j = 0; j < k; j++) l.push(readAnnotation(r, cp, utf));
            attrs[name] = l; break;
          }
          case 'RuntimeVisibleParameterAnnotations': case 'RuntimeInvisibleParameterAnnotations': {
            const np = r.u1(); const l = [];
            for (let j = 0; j < np; j++) { const k = r.u2(); const a = []; for (let q = 0; q < k; q++) a.push(readAnnotation(r, cp, utf)); l.push(a); }
            attrs[name] = l; break;
          }
          case 'AnnotationDefault': attrs[name] = readElementValue(r, cp, utf); break;
          case 'Record': {
            const k = r.u2(); const l = [];
            for (let j = 0; j < k; j++) { const c = { name: utf(r.u2()), desc: utf(r.u2()) }; c.attrs = readAttrs(r, cp, utf, cls, c); l.push(c); }
            attrs[name] = l; break;
          }
          case 'PermittedSubclasses': case 'NestMembers': { const k = r.u2(); const l = []; for (let j = 0; j < k; j++) l.push(cls(r.u2())); attrs[name] = l; break; }
          case 'NestHost': attrs[name] = cls(r.u2()); break;
          case 'EnclosingMethod': attrs[name] = { cls: cls(r.u2()), m: r.u2() }; break;
          case 'SourceDebugExtension': attrs[name] = mutf8(r.b, r.p, len); break;
          default: attrs[name] = { raw: true, len };
        }
      } catch (e) { attrs.__errors = (attrs.__errors || []).concat(name + ': ' + e.message); }
      r.p = end;
    }
    return attrs;
  }

  function readAnnotation(r, cp, utf) {
    const type = utf(r.u2()); const n = r.u2(); const values = {};
    for (let i = 0; i < n; i++) { const k = utf(r.u2()); values[k] = readElementValue(r, cp, utf); }
    return { type, values };
  }
  function readElementValue(r, cp, utf) {
    const tag = String.fromCharCode(r.u1());
    switch (tag) {
      case 'B': case 'C': case 'D': case 'F': case 'I': case 'J': case 'S': case 'Z': case 's': {
        const e = cp[r.u2()]; return { tag, v: e ? e.v : null };
      }
      case 'e': return { tag, type: utf(r.u2()), v: utf(r.u2()) };
      case 'c': return { tag, v: utf(r.u2()) };
      case '@': return { tag, v: readAnnotation(r, cp, utf) };
      case '[': { const n = r.u2(); const l = []; for (let i = 0; i < n; i++) l.push(readElementValue(r, cp, utf)); return { tag, v: l }; }
      default: throw new Error('Bad element value tag ' + tag);
    }
  }

  /* ---------- Descriptors ---------- */
  function parseMethodDesc(desc) {
    const args = []; let i = 1;
    if (!desc || desc[0] !== '(') return { args: [], ret: 'V' };
    while (desc[i] !== ')' && i < desc.length) { const s = i; i = skipType(desc, i); args.push(desc.slice(s, i)); }
    return { args, ret: desc.slice(i + 1) };
  }
  function skipType(d, i) {
    while (d[i] === '[') i++;
    if (d[i] === 'L') { const e = d.indexOf(';', i); return e < 0 ? d.length : e + 1; }
    return i + 1;
  }
  const PRIM = { B: 'byte', C: 'char', D: 'double', F: 'float', I: 'int', J: 'long', S: 'short', Z: 'boolean', V: 'void' };
  function typeName(desc, simple) {
    if (!desc) return 'Object';
    let dims = 0; while (desc[dims] === '[') dims++;
    const base = desc.slice(dims);
    let n = PRIM[base] || (base[0] === 'L' ? base.slice(1, -1) : base);
    if (base[0] === 'L') n = simple ? simple(n) : n.replace(/\//g, '.');
    return n + '[]'.repeat(dims);
  }
  function isWide(desc) { return desc === 'J' || desc === 'D'; }

  /* ---------- Opcodes ---------- */
  const OPS = ['nop', 'aconst_null', 'iconst_m1', 'iconst_0', 'iconst_1', 'iconst_2', 'iconst_3', 'iconst_4', 'iconst_5', 'lconst_0', 'lconst_1', 'fconst_0', 'fconst_1', 'fconst_2', 'dconst_0', 'dconst_1',
    'bipush', 'sipush', 'ldc', 'ldc_w', 'ldc2_w', 'iload', 'lload', 'fload', 'dload', 'aload', 'iload_0', 'iload_1', 'iload_2', 'iload_3', 'lload_0', 'lload_1', 'lload_2', 'lload_3', 'fload_0', 'fload_1', 'fload_2', 'fload_3', 'dload_0', 'dload_1', 'dload_2', 'dload_3', 'aload_0', 'aload_1', 'aload_2', 'aload_3',
    'iaload', 'laload', 'faload', 'daload', 'aaload', 'baload', 'caload', 'saload', 'istore', 'lstore', 'fstore', 'dstore', 'astore', 'istore_0', 'istore_1', 'istore_2', 'istore_3', 'lstore_0', 'lstore_1', 'lstore_2', 'lstore_3', 'fstore_0', 'fstore_1', 'fstore_2', 'fstore_3', 'dstore_0', 'dstore_1', 'dstore_2', 'dstore_3', 'astore_0', 'astore_1', 'astore_2', 'astore_3',
    'iastore', 'lastore', 'fastore', 'dastore', 'aastore', 'bastore', 'castore', 'sastore', 'pop', 'pop2', 'dup', 'dup_x1', 'dup_x2', 'dup2', 'dup2_x1', 'dup2_x2', 'swap',
    'iadd', 'ladd', 'fadd', 'dadd', 'isub', 'lsub', 'fsub', 'dsub', 'imul', 'lmul', 'fmul', 'dmul', 'idiv', 'ldiv', 'fdiv', 'ddiv', 'irem', 'lrem', 'frem', 'drem', 'ineg', 'lneg', 'fneg', 'dneg',
    'ishl', 'lshl', 'ishr', 'lshr', 'iushr', 'lushr', 'iand', 'land', 'ior', 'lor', 'ixor', 'lxor', 'iinc',
    'i2l', 'i2f', 'i2d', 'l2i', 'l2f', 'l2d', 'f2i', 'f2l', 'f2d', 'd2i', 'd2l', 'd2f', 'i2b', 'i2c', 'i2s',
    'lcmp', 'fcmpl', 'fcmpg', 'dcmpl', 'dcmpg', 'ifeq', 'ifne', 'iflt', 'ifge', 'ifgt', 'ifle', 'if_icmpeq', 'if_icmpne', 'if_icmplt', 'if_icmpge', 'if_icmpgt', 'if_icmple', 'if_acmpeq', 'if_acmpne',
    'goto', 'jsr', 'ret', 'tableswitch', 'lookupswitch', 'ireturn', 'lreturn', 'freturn', 'dreturn', 'areturn', 'return',
    'getstatic', 'putstatic', 'getfield', 'putfield', 'invokevirtual', 'invokespecial', 'invokestatic', 'invokeinterface', 'invokedynamic',
    'new', 'newarray', 'anewarray', 'arraylength', 'athrow', 'checkcast', 'instanceof', 'monitorenter', 'monitorexit', 'wide', 'multianewarray', 'ifnull', 'ifnonnull', 'goto_w', 'jsr_w'];

  const ATYPE = { 4: 'Z', 5: 'C', 6: 'F', 7: 'D', 8: 'B', 9: 'S', 10: 'I', 11: 'J' };

  /** Disassemble a code array into instruction objects. */
  function disassemble(code) {
    const insns = []; const dv = new DataView(code.buffer, code.byteOffset, code.byteLength);
    let p = 0;
    const s1 = o => dv.getInt8(o), s2 = o => dv.getInt16(o), u2 = o => dv.getUint16(o), s4 = o => dv.getInt32(o);
    while (p < code.length) {
      const pc = p; let op = code[p++]; const ins = { pc, op, name: OPS[op] || ('op_' + op) };
      try {
        if (op === 0xc4) { // wide
          const real = code[p++]; ins.op = op = real; ins.name = OPS[real]; ins.wide = true;
          ins.idx = u2(p); p += 2;
          if (real === 0x84) { ins.inc = s2(p); p += 2; }
        } else if (op >= 0x15 && op <= 0x19 || op >= 0x36 && op <= 0x3a || op === 0xa9) { ins.idx = code[p++]; }
        else if (op >= 0x1a && op <= 0x2d) { ins.idx = (op - 0x1a) & 3; }
        else if (op >= 0x3b && op <= 0x4e) { ins.idx = (op - 0x3b) & 3; }
        else if (op === 0x10) { ins.val = s1(p); p += 1; }
        else if (op === 0x11) { ins.val = s2(p); p += 2; }
        else if (op === 0x12) { ins.cpi = code[p++]; }
        else if (op === 0x13 || op === 0x14) { ins.cpi = u2(p); p += 2; }
        else if (op === 0x84) { ins.idx = code[p++]; ins.inc = s1(p); p += 1; }
        else if (op >= 0x99 && op <= 0xa8 || op === 0xc6 || op === 0xc7) { ins.target = pc + s2(p); p += 2; }
        else if (op === 0xc8 || op === 0xc9) { ins.target = pc + s4(p); p += 4; }
        else if (op === 0xaa) {
          p = (p + 3) & ~3; const def = pc + s4(p); const lo = s4(p + 4), hi = s4(p + 8); p += 12;
          if (hi - lo > 65535 || hi < lo) throw new Error('bad tableswitch');
          const cases = []; for (let k = lo; k <= hi; k++) { cases.push({ key: k, target: pc + s4(p) }); p += 4; }
          ins.def = def; ins.cases = cases;
        } else if (op === 0xab) {
          p = (p + 3) & ~3; const def = pc + s4(p); const n = s4(p + 4); p += 8;
          if (n < 0 || n > 65535) throw new Error('bad lookupswitch');
          const cases = []; for (let k = 0; k < n; k++) { cases.push({ key: s4(p), target: pc + s4(p + 4) }); p += 8; }
          ins.def = def; ins.cases = cases;
        } else if (op >= 0xb2 && op <= 0xb8 || op === 0xbb || op === 0xbd || op === 0xc0 || op === 0xc1) { ins.cpi = u2(p); p += 2; }
        else if (op === 0xb9) { ins.cpi = u2(p); ins.count = code[p + 2]; p += 4; }
        else if (op === 0xba) { ins.cpi = u2(p); p += 4; }
        else if (op === 0xbc) { ins.atype = ATYPE[code[p++]] || 'I'; }
        else if (op === 0xc5) { ins.cpi = u2(p); ins.dims = code[p + 2]; p += 3; }
        else if (op > 0xc9) { ins.invalid = true; }
      } catch (e) { ins.invalid = true; ins.err = e.message; insns.push(ins); break; }
      ins.len = p - pc;
      insns.push(ins);
    }
    return insns;
  }

  function accessString(acc, kind) {
    const out = [];
    if (acc & ACC.PUBLIC) out.push('public'); if (acc & ACC.PRIVATE) out.push('private'); if (acc & ACC.PROTECTED) out.push('protected');
    if (kind !== 'class' || true) { if (acc & ACC.ABSTRACT && !(kind === 'class' && acc & ACC.INTERFACE)) out.push('abstract'); }
    if (acc & ACC.STATIC) out.push('static');
    if (acc & ACC.FINAL && !(kind === 'class' && acc & ACC.ENUM)) out.push('final');
    if (kind === 'method') { if (acc & ACC.SYNCHRONIZED) out.push('synchronized'); if (acc & ACC.NATIVE) out.push('native'); if (acc & ACC.STRICT) out.push('strictfp'); }
    if (kind === 'field') { if (acc & ACC.VOLATILE) out.push('volatile'); if (acc & ACC.TRANSIENT) out.push('transient'); }
    return out.join(' ');
  }

  root.UClass = { parse, disassemble, parseMethodDesc, typeName, isWide, skipType, OPS, ACC, CP_TAGS, javaVersion, accessString, mutf8 };
})(typeof self !== 'undefined' ? self : this);
