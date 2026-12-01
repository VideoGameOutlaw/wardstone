// Intervals and octagons over int, independent of the C++ implementation.
import { INT_MAX, INT_MIN, negate, type Cmp, type Cond, type Expr } from "./lang.ts";

export type Itv = { lo: number; hi: number };
export const TOP: Itv = { lo: INT_MIN, hi: INT_MAX };
export const empty = (a: Itv): boolean => a.lo > a.hi;
const meetI = (a: Itv, b: Itv): Itv => ({ lo: Math.max(a.lo, b.lo), hi: Math.min(a.hi, b.hi) });
const joinI = (a: Itv, b: Itv): Itv => ({ lo: Math.min(a.lo, b.lo), hi: Math.max(a.hi, b.hi) });

const fl = (x: number): number => Math.floor(x);
const hull = (xs: number[]): Itv => ({ lo: Math.min(...xs) + 0, hi: Math.max(...xs) + 0 });

export type Issue = { line: number; what: string };

// A linear form with an interval constant: terms are variable -> coefficient.
type Lin = { t: Map<number, number>; c: Itv };

export class State {
  readonly n: number;
  bottom = false;
  m: Float64Array; // (2n)^2 octagon matrix; entry (i, j) bounds V_i - V_j
  readonly relational: boolean;

  constructor(n: number, relational: boolean) {
    this.n = n;
    this.relational = relational;
    this.m = new Float64Array(4 * n * n).fill(Infinity);
    for (let i = 0; i < 2 * n; i++) this.m[i * 2 * n + i] = 0;
  }
  static entry(n: number, relational: boolean): State {
    const s = new State(n, relational);
    for (let v = 0; v < n; v++) s.setRange(v, { lo: 0, hi: 0 });
    s.close();
    return s;
  }
  static none(n: number, relational: boolean): State {
    const s = new State(n, relational);
    s.bottom = true;
    return s;
  }
  clone(): State {
    const s = new State(this.n, this.relational);
    s.bottom = this.bottom;
    s.m = this.m.slice();
    return s;
  }
  at(i: number, j: number): number { return this.m[i * 2 * this.n + j]!; }
  private put(i: number, j: number, c: number): void { if (c < this.at(i, j)) { this.m[i * 2 * this.n + j] = c; this.m[(j ^ 1) * 2 * this.n + (i ^ 1)] = c; } }

  range(v: number): Itv {
    const hi = this.at(2 * v, 2 * v + 1), lo = this.at(2 * v + 1, 2 * v);
    return { lo: Math.max(INT_MIN, lo === Infinity ? INT_MIN : -fl(lo / 2) + 0), hi: Math.min(INT_MAX, hi === Infinity ? INT_MAX : fl(hi / 2)) };
  }
  // Upper bound of a*x + b*y.
  pair(x: number, a: number, y: number, b: number): number { return this.at(a > 0 ? 2 * x : 2 * x + 1, b > 0 ? 2 * y + 1 : 2 * y); }
  setRange(v: number, r: Itv): void {
    if (r.hi < INT_MAX) this.put(2 * v, 2 * v + 1, 2 * r.hi);
    if (r.lo > INT_MIN) this.put(2 * v + 1, 2 * v, -2 * r.lo);
    if (empty(r)) this.bottom = true;
  }
  close(): void {
    if (this.bottom) return;
    const N = 2 * this.n, m = this.m;
    if (this.relational) for (let k = 0; k < N; k++) for (let i = 0; i < N; i++) {
      const ik = m[i * N + k]!;
      if (ik === Infinity) continue;
      for (let j = 0; j < N; j++) { const c = ik + m[k * N + j]!; if (c < m[i * N + j]!) m[i * N + j] = c; }
    }
    for (let i = 0; i < N; i++) { const u = m[i * N + (i ^ 1)]!; if (u !== Infinity) m[i * N + (i ^ 1)] = 2 * fl(u / 2); }
    if (this.relational) for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
      const c = fl(m[i * N + (i ^ 1)]! / 2) + fl(m[(j ^ 1) * N + j]! / 2);
      if (c < m[i * N + j]!) m[i * N + j] = c;
    }
    for (let i = 0; i < N; i++) {
      if (m[i * N + i]! < 0 || m[i * N + (i ^ 1)]! + m[(i ^ 1) * N + i]! < 0) { this.bottom = true; return; }
      m[i * N + i] = 0;
    }
  }
  forget(v: number): void {
    const N = 2 * this.n;
    for (let i = 0; i < N; i++) for (const k of [2 * v, 2 * v + 1]) { this.m[i * N + k] = Infinity; this.m[k * N + i] = Infinity; }
    for (const k of [2 * v, 2 * v + 1]) this.m[k * N + k] = 0;
  }
  leq(o: State): boolean {
    if (this.bottom) return true;
    if (o.bottom) return false;
    return this.m.every((c, i) => c <= o.m[i]!);
  }
  join(o: State): State {
    if (this.bottom) return o.clone();
    if (o.bottom) return this.clone();
    const r = this.clone();
    r.m = this.m.map((c, i) => Math.max(c, o.m[i]!));
    return r;
  }
  widen(o: State): State {
    if (this.bottom) return o.clone();
    if (o.bottom) return this.clone();
    const r = this.clone();
    r.m = this.m.map((c, i) => (o.m[i]! > c ? Infinity : c));
    return r;
  }
  contains(env: number[]): boolean {
    if (this.bottom) return false;
    const N = 2 * this.n;
    const v = (i: number): number => (i % 2 ? -1 : 1) * env[i >> 1]!;
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) if (v(i) - v(j) > this.at(i, j)) return false;
    return true;
  }

  // --- expressions
  eval(e: Expr, issues: Issue[] | null, line: number): Itv {
    const note = (what: string): void => { issues?.push({ line, what }); };
    const clip = (r: Itv): Itv => {
      if (r.lo < INT_MIN || r.hi > INT_MAX) note(`signed overflow: result ${showItv(r)}`);
      return meetI(r, TOP);
    };
    switch (e.k) {
      case "num": return { lo: e.v, hi: e.v };
      case "var": return this.range(e.v);
      case "input": return { lo: e.lo, hi: e.hi };
      case "neg": { const a = this.eval(e.a, issues, line); return clip({ lo: -a.hi + 0, hi: -a.lo + 0 }); }
      case "bin": {
        const a = this.eval(e.a, issues, line), b = this.eval(e.b, issues, line);
        if (empty(a) || empty(b)) return { lo: 1, hi: 0 };
        switch (e.op) {
          case "+": return clip(this.tight(e, { lo: a.lo + b.lo, hi: a.hi + b.hi }));
          case "-": return clip(this.tight(e, { lo: a.lo - b.hi, hi: a.hi - b.lo }));
          case "*": return clip(hull([a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]));
          default: {
            if (b.lo <= 0 && b.hi >= 0) note("division by zero");
            if (a.lo === INT_MIN && b.lo <= -1 && b.hi >= -1) note("signed overflow: minimum divided by -1");
            if (e.op === "/") {
              const xs: number[] = [];
              const part = (l: number, h: number): void => { if (l <= h) for (const n of [a.lo, a.hi]) for (const d of [l, h]) xs.push(Math.trunc(n / d)); };
              part(b.lo, Math.min(b.hi, -1));
              part(Math.max(b.lo, 1), b.hi);
              return xs.length ? meetI(hull(xs), TOP) : { lo: 1, hi: 0 };
            }
            const M = Math.max(Math.abs(b.lo), Math.abs(b.hi));
            if (M === 0) return { lo: 1, hi: 0 };
            const mn = b.lo > 0 ? b.lo : b.hi < 0 ? -b.hi : 1;
            if (a.lo > -mn && a.hi < mn) return a;
            return { lo: a.lo < 0 ? Math.max(a.lo, -(M - 1)) : 0, hi: a.hi > 0 ? Math.min(a.hi, M - 1) : 0 };
          }
        }
      }
    }
  }
  private tight(e: Expr, r: Itv): Itv {
    if (!this.relational) return r;
    const l = this.lin(e);
    if (!l) return r;
    return meetI(r, { lo: -this.linMax({ t: new Map([...l.t].map(([v, k]) => [v, -k])), c: { lo: -l.c.hi, hi: -l.c.lo } }) + 0, hi: this.linMax(l) });
  }
  private lin(e: Expr): Lin | null {
    const box = (): Lin => ({ t: new Map(), c: this.eval(e, null, 0) });
    switch (e.k) {
      case "num": case "input": return box();
      case "var": return { t: new Map([[e.v, 1]]), c: { lo: 0, hi: 0 } };
      case "neg": { const a = this.lin(e.a); return a && scale(a, -1); }
      case "bin": {
        if (e.op === "+" || e.op === "-") {
          const a = this.lin(e.a), b = this.lin(e.b);
          return a && b && add(a, e.op === "+" ? b : scale(b, -1));
        }
        if (e.op === "*") {
          if (e.a.k === "num") { const b = this.lin(e.b); return b && scale(b, e.a.v); }
          if (e.b.k === "num") { const a = this.lin(e.a); return a && scale(a, e.b.v); }
        }
        return box();
      }
    }
  }
  private linMax(l: Lin): number {
    let s = l.c.hi;
    const one = (v: number, k: number): number => { const r = this.range(v); return k > 0 ? k * r.hi : k * r.lo; };
    for (const [v, k] of l.t) s += one(v, k);
    const ts = [...l.t];
    if (ts.length === 2) {
      const [[x, a], [y, b]] = ts as [[number, number], [number, number]];
      if (Math.abs(a) === 1 && Math.abs(b) === 1) s = Math.min(s, this.pair(x, a, y, b) + l.c.hi);
    }
    return s;
  }

  // --- transfer functions; each returns a closed state
  assign(v: number, e: Expr, issues: Issue[] | null, line: number): State {
    const s = this.clone();
    if (s.bottom) return s;
    const r = this.eval(e, issues, line);
    if (empty(r)) { s.bottom = true; return s; }
    const l = this.relational ? this.lin(e) : null;
    const N = 2 * s.n;
    const self = l?.t.get(v) ?? 0;
    const only = l !== null && l.t.size === 1 && self === 1;
    if (only && l) {
      const p = 2 * v, q = p + 1;
      const sh = (i: number, j: number, d: number): void => { s.m[i * N + j] = s.m[i * N + j]! + d; };
      for (let k = 0; k < N; k++) if (k !== p && k !== q) { sh(p, k, l.c.hi); sh(k, p, -l.c.lo); sh(q, k, -l.c.lo); sh(k, q, l.c.hi); }
      sh(p, q, 2 * l.c.hi);
      sh(q, p, -2 * l.c.lo);
    } else {
      s.forget(v);
      if (l && self === 0) for (const [y, k] of l.t) if (Math.abs(k) === 1) {
        // v - k*y lies in the range of the remaining terms
        let lo = l.c.lo, hi = l.c.hi;
        for (const [z, c] of l.t) if (z !== y) { const q = this.range(z); lo += c > 0 ? c * q.lo : c * q.hi; hi += c > 0 ? c * q.hi : c * q.lo; }
        s.put(2 * v, k > 0 ? 2 * y : 2 * y + 1, hi);
        s.put(2 * v + 1, k > 0 ? 2 * y + 1 : 2 * y, -lo);
      }
    }
    s.setRange(v, r);
    s.close();
    return s;
  }
  assume(c: Cond): State {
    let s = this.clone();
    if (s.bottom) return s;
    const a = s.eval(c.a, null, 0), b = s.eval(c.b, null, 0);
    if (empty(a) || empty(b) || never(c.op, a, b)) { s.bottom = true; return s; }
    // interval refinement of plain variables and of one-variable linear sides
    const refine = (e: Expr, r: Itv): void => {
      if (e.k === "var") s.setRange(e.v, meetI(s.range(e.v), r));
      else if (e.k === "bin" && (e.op === "+" || e.op === "-")) {
        const x = s.eval(e.a, null, 0), y = s.eval(e.b, null, 0);
        refine(e.a, e.op === "+" ? { lo: r.lo - y.hi, hi: r.hi - y.lo } : { lo: r.lo + y.lo, hi: r.hi + y.hi });
        refine(e.b, e.op === "+" ? { lo: r.lo - x.hi, hi: r.hi - x.lo } : { lo: x.lo - r.hi, hi: x.hi - r.lo });
      } else if (e.k === "bin" && e.op === "*") {
        const inv = (x: Expr, k: number): void => { if (k > 0) refine(x, { lo: Math.ceil(r.lo / k), hi: fl(r.hi / k) }); else if (k < 0) refine(x, { lo: Math.ceil(r.hi / k), hi: fl(r.lo / k) }); };
        if (e.b.k === "num") inv(e.a, e.b.v);
        else if (e.a.k === "num") inv(e.b, e.a.v);
      }
    };
    const [ra, rb] = sides(c.op, a, b);
    refine(c.a, ra);
    refine(c.b, rb);
    if (s.relational && !s.bottom) {
      const la = s.lin(c.a), lb = s.lin(c.b);
      if (la && lb) {
        const d = add(la, scale(lb, -1));
        const le = (l: Lin, slack: number): void => { // l + slack <= 0
          const ts = [...l.t];
          const k = -(l.c.lo + slack);
          if (ts.length === 1) { const [x, p] = ts[0]!; if (Math.abs(p) === 1) s.put(p > 0 ? 2 * x : 2 * x + 1, p > 0 ? 2 * x + 1 : 2 * x, 2 * k); }
          if (ts.length === 2) { const [[x, p], [y, q]] = ts as [[number, number], [number, number]]; if (Math.abs(p) === 1 && Math.abs(q) === 1) s.put(p > 0 ? 2 * x : 2 * x + 1, q > 0 ? 2 * y + 1 : 2 * y, k); }
        };
        const n = scale(d, -1);
        if (c.op === "<") le(d, 1);
        else if (c.op === "<=") le(d, 0);
        else if (c.op === ">") le(n, 1);
        else if (c.op === ">=") le(n, 0);
        else if (c.op === "==") { le(d, 0); le(n, 0); }
        else { if (s.linMax(d) === 0) le(d, 1); if (s.linMax(n) === 0) le(n, 1); }
      }
    }
    s.close();
    if (!s.bottom) for (let v = 0; v < s.n; v++) if (empty(s.range(v))) s.bottom = true;
    return s;
  }
  proves(c: Cond): boolean { return this.bottom || this.assume(negate(c)).bottom; }

  constraints(vars: string[]): string[] {
    if (!this.relational || this.bottom) return [];
    const out: string[] = [];
    for (let x = 0; x < this.n; x++) for (let y = x + 1; y < this.n; y++) for (const a of [1, -1]) for (const b of [1, -1]) {
      const c = this.pair(x, a, y, b);
      if (c === Infinity) continue;
      const rx = this.range(x), ry = this.range(y);
      if ((a > 0 ? rx.hi : -rx.lo) + (b > 0 ? ry.hi : -ry.lo) <= c) continue;
      out.push(a < 0 && b > 0 ? `${vars[y]} - ${vars[x]} <= ${c}` : `${a < 0 ? "-" : ""}${vars[x]} ${b < 0 ? "-" : "+"} ${vars[y]} <= ${c}`);
    }
    return out;
  }
}

function add(a: Lin, b: Lin): Lin {
  const t = new Map(a.t);
  for (const [v, k] of b.t) { const s = (t.get(v) ?? 0) + k; if (s) t.set(v, s); else t.delete(v); }
  return { t, c: { lo: a.c.lo + b.c.lo, hi: a.c.hi + b.c.hi } };
}
function scale(a: Lin, k: number): Lin {
  if (k === 0) return { t: new Map(), c: { lo: 0, hi: 0 } };
  return { t: new Map([...a.t].map(([v, c]) => [v, c * k])), c: k > 0 ? { lo: a.c.lo * k, hi: a.c.hi * k } : { lo: a.c.hi * k + 0, hi: a.c.lo * k + 0 } };
}
function never(op: Cmp, a: Itv, b: Itv): boolean {
  switch (op) {
    case "<": return a.lo >= b.hi;
    case "<=": return a.lo > b.hi;
    case ">": return a.hi <= b.lo;
    case ">=": return a.hi < b.lo;
    case "==": return a.hi < b.lo || b.hi < a.lo;
    case "!=": return a.lo === a.hi && b.lo === b.hi && a.lo === b.lo;
  }
}
function sides(op: Cmp, a: Itv, b: Itv): [Itv, Itv] {
  const cut = (x: Itv, v: number): Itv => ({ lo: x.lo === v ? v + 1 : x.lo, hi: x.hi === v ? v - 1 : x.hi });
  switch (op) {
    case "<": return [{ lo: a.lo, hi: Math.min(a.hi, b.hi - 1) }, { lo: Math.max(b.lo, a.lo + 1), hi: b.hi }];
    case "<=": return [{ lo: a.lo, hi: Math.min(a.hi, b.hi) }, { lo: Math.max(b.lo, a.lo), hi: b.hi }];
    case ">": return [{ lo: Math.max(a.lo, b.lo + 1), hi: a.hi }, { lo: b.lo, hi: Math.min(b.hi, a.hi - 1) }];
    case ">=": return [{ lo: Math.max(a.lo, b.lo), hi: a.hi }, { lo: b.lo, hi: Math.min(b.hi, a.hi) }];
    case "==": return [meetI(a, b), meetI(a, b)];
    case "!=": return [b.lo === b.hi ? cut(a, b.lo) : a, a.lo === a.hi ? cut(b, a.lo) : b];
  }
}
export const bound = (x: number): string => (x <= INT_MIN ? "min" : x >= INT_MAX ? "max" : String(x).replace("-", "−"));
export const showItv = (r: Itv): string => (empty(r) ? "empty" : r.lo === r.hi ? bound(r.lo) : `[${bound(r.lo)}, ${bound(r.hi)}]`);
export { joinI };
