// The mini-language: a subset of C over int variables. A program here is also a valid
// body for the C++ tool, with input(a, b) standing for __wardstone_int(a, b).

export const INT_MIN = -2147483648;
export const INT_MAX = 2147483647;

export type Cmp = "<" | "<=" | ">" | ">=" | "==" | "!=";
export type Expr =
  | { k: "num"; v: number }
  | { k: "var"; v: number }
  | { k: "input"; lo: number; hi: number }
  | { k: "neg"; a: Expr }
  | { k: "bin"; op: "+" | "-" | "*" | "/" | "%"; a: Expr; b: Expr };
export type Cond = { op: Cmp; a: Expr; b: Expr };
export type Action =
  | { k: "skip" }
  | { k: "assign"; v: number; e: Expr }
  | { k: "assume"; c: Cond }
  | { k: "assert"; c: Cond };
export type Edge = { from: number; to: number; act: Action; line: number; text: string };
export type Node = { id: number; line: number; loop: boolean; label: string };
export type Cfg = { nodes: Node[]; edges: Edge[]; vars: string[]; entry: number; exit: number };

export class SyntaxFault extends Error {
  readonly line: number;
  constructor(line: number, message: string) {
    super(message);
    this.line = line;
  }
}

type Tok = { s: string; line: number };

function lex(src: string): Tok[] {
  const out: Tok[] = [];
  const re = /\s+|\/\/[^\n]*|\d+|[A-Za-z_]\w*|<=|>=|==|!=|\+\+|--|\+=|-=|./gy;
  let line = 1;
  for (let m = re.exec(src); m; m = re.exec(src)) {
    const s = m[0];
    if (!/^(\s|\/\/)/.test(s)) out.push({ s, line });
    line += s.split("\n").length - 1;
  }
  return out;
}

const flipped: Record<Cmp, Cmp> = { "<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "==" };
export const negate = (c: Cond): Cond => ({ op: flipped[c.op], a: c.a, b: c.b });

export function showExpr(e: Expr, vars: string[]): string {
  switch (e.k) {
    case "num": return String(e.v);
    case "var": return vars[e.v] ?? "?";
    case "input": return `input(${e.lo}, ${e.hi})`;
    case "neg": return `-${showExpr(e.a, vars)}`;
    case "bin": return `${wrap(e.a, e.op, vars)} ${e.op} ${wrap(e.b, e.op, vars, true)}`;
  }
}
function wrap(e: Expr, op: string, vars: string[], right = false): string {
  const s = showExpr(e, vars);
  const tight = op === "*" || op === "/" || op === "%";
  return e.k === "bin" && (right || (tight && (e.op === "+" || e.op === "-"))) ? `(${s})` : s;
}
export const showCond = (c: Cond, vars: string[]): string => `${showExpr(c.a, vars)} ${c.op} ${showExpr(c.b, vars)}`;

export function parse(src: string): Cfg {
  const t = lex(src);
  let p = 0;
  let depth = 0;
  const vars: string[] = [];
  const nodes: Node[] = [];
  const edges: Edge[] = [];
  const last = t.length ? t[t.length - 1]!.line : 1;
  const peek = (): string => t[p]?.s ?? "";
  const line = (): number => t[p]?.line ?? last;
  const fail = (m: string): never => {
    throw new SyntaxFault(line(), m);
  };
  const need = (s: string): void => {
    if (peek() !== s) fail(`expected '${s}'${peek() ? ` before '${peek()}'` : " before the end"}`);
    p++;
  };
  const node = (loop: boolean, label: string): number => {
    if (nodes.length >= 60) fail("the program is too long for the plan (60 points)");
    nodes.push({ id: nodes.length, line: line(), loop, label });
    return nodes.length - 1;
  };
  const edge = (from: number, to: number, act: Action, ln: number, text: string): void => {
    edges.push({ from, to, act, line: ln, text });
  };
  const constant = (): number => {
    let s = 1;
    if (peek() === "-") { s = -1; p++; }
    if (!/^\d+$/.test(peek())) fail("expected a number");
    const v = s * Number(t[p++]!.s);
    if (v < INT_MIN || v > INT_MAX) fail("number does not fit in int");
    return v;
  };
  const prim = (): Expr => {
    if (++depth > 40) fail("expression is nested too deeply");
    let r: Expr;
    const s = peek();
    if (/^\d+$/.test(s)) r = { k: "num", v: constant() };
    else if (s === "(") { p++; r = sum(); need(")"); }
    else if (s === "-") { p++; const a = prim(); r = a.k === "num" ? { k: "num", v: -a.v } : { k: "neg", a }; }
    else if (s === "input") {
      p++; need("(");
      const lo = constant(); need(",");
      const hi = constant(); need(")");
      if (lo > hi) fail("input(a, b) needs a <= b");
      r = { k: "input", lo, hi };
    } else if (/^[A-Za-z_]\w*$/.test(s)) {
      const i = vars.indexOf(s);
      if (i < 0) fail(`'${s}' is not declared`);
      p++;
      r = { k: "var", v: i };
    } else r = fail(s ? `unexpected '${s}'` : "unexpected end");
    depth--;
    return r;
  };
  const term = (): Expr => {
    let a = prim();
    while (peek() === "*" || peek() === "/" || peek() === "%") {
      const op = t[p++]!.s as "*" | "/" | "%";
      a = { k: "bin", op, a, b: prim() };
    }
    return a;
  };
  const sum = (): Expr => {
    let a = term();
    while (peek() === "+" || peek() === "-") {
      const op = t[p++]!.s as "+" | "-";
      a = { k: "bin", op, a, b: term() };
    }
    return a;
  };
  const cond = (): Cond => {
    const a = sum();
    const op = peek();
    if (!(op in flipped)) fail("expected a comparison");
    p++;
    return { op: op as Cmp, a, b: sum() };
  };
  const stmt = (at: number): number => {
    const ln = line();
    if (peek() === "{") {
      p++;
      while (peek() !== "}") {
        if (!peek()) fail("missing '}'");
        at = stmt(at);
      }
      p++;
      return at;
    }
    if (peek() === ";") { p++; return at; }
    if (peek() === "while") {
      p++; need("(");
      const c = cond();
      need(")");
      const head = node(true, "loop");
      nodes[head]!.line = ln;
      edge(at, head, { k: "skip" }, ln, "enter");
      const body = node(false, "");
      edge(head, body, { k: "assume", c }, ln, showCond(c, vars));
      const end = stmt(body);
      edge(end, head, { k: "skip" }, ln, "again");
      const out = node(false, "");
      const n = negate(c);
      edge(head, out, { k: "assume", c: n }, ln, showCond(n, vars));
      return out;
    }
    if (peek() === "if") {
      p++; need("(");
      const c = cond();
      need(")");
      const yes = node(false, ""), no = node(false, "");
      const n = negate(c);
      edge(at, yes, { k: "assume", c }, ln, showCond(c, vars));
      edge(at, no, { k: "assume", c: n }, ln, showCond(n, vars));
      const a = stmt(yes);
      let b = no;
      if (peek() === "else") { p++; b = stmt(no); }
      const j = node(false, "join");
      edge(a, j, { k: "skip" }, ln, "");
      edge(b, j, { k: "skip" }, ln, "");
      return j;
    }
    if (peek() === "assert" || peek() === "assume") {
      const k = t[p++]!.s as "assert" | "assume";
      need("(");
      const c = cond();
      need(")"); need(";");
      const n = node(false, "");
      edge(at, n, { k, c }, ln, `${k} ${showCond(c, vars)}`);
      return n;
    }
    const decl = peek() === "int";
    if (decl) p++;
    const name = peek();
    if (!/^[A-Za-z_]\w*$/.test(name) || ["int", "while", "if", "else", "input", "assert", "assume"].includes(name)) fail(name ? `unexpected '${name}'` : "unexpected end");
    let v = vars.indexOf(name);
    if (decl && v >= 0) fail(`'${name}' is declared twice`);
    if (!decl && v < 0) fail(`'${name}' is not declared`);
    p++;
    let e: Expr;
    const op = peek();
    if (op === "=") { p++; e = sum(); }
    else if (!decl && (op === "++" || op === "--")) { p++; e = { k: "bin", op: op === "++" ? "+" : "-", a: { k: "var", v }, b: { k: "num", v: 1 } }; }
    else if (!decl && (op === "+=" || op === "-=")) { p++; e = { k: "bin", op: op === "+=" ? "+" : "-", a: { k: "var", v }, b: sum() }; }
    else e = fail("expected '='");
    need(";");
    if (decl) {
      if (vars.length >= 6) fail("at most six variables");
      vars.push(name);
      v = vars.length - 1;
    }
    const n = node(false, "");
    edge(at, n, { k: "assign", v, e }, ln, `${name} = ${showExpr(e, vars)}`);
    return n;
  };
  const entry = node(false, "gate");
  let at = entry;
  while (p < t.length) at = stmt(at);
  nodes[at]!.label = "end";
  return { nodes, edges, vars, entry, exit: at };
}

// --- concrete execution ---------------------------------------------------------

export type Sample = { node: number; env: number[] };

class Fault extends Error {}

function evalC(e: Expr, env: number[], rnd: () => number): number {
  switch (e.k) {
    case "num": return e.v;
    case "var": return env[e.v]!;
    case "input": { const r = rnd(); return r < 0.1 ? e.lo : r > 0.9 ? e.hi : e.lo + Math.floor(((r - 0.1) / 0.8) * (e.hi - e.lo + 1)); }
    case "neg": return range(-evalC(e.a, env, rnd));
    case "bin": {
      const a = evalC(e.a, env, rnd), b = evalC(e.b, env, rnd);
      switch (e.op) {
        case "+": return range(a + b);
        case "-": return range(a - b);
        case "*": return range(a * b);
        case "/": if (b === 0) throw new Fault("division by zero"); return range(Math.trunc(a / b));
        case "%": if (b === 0) throw new Fault("division by zero"); return (a % b) + 0;
      }
    }
  }
}
// Doubles hold every int product that matters: anything inexact is far outside the range.
function range(v: number): number {
  if (v < INT_MIN || v > INT_MAX) throw new Fault("signed overflow");
  return v + 0;
}
export function holds(c: Cond, a: number, b: number): boolean {
  switch (c.op) {
    case "<": return a < b;
    case "<=": return a <= b;
    case ">": return a > b;
    case ">=": return a >= b;
    case "==": return a === b;
    case "!=": return a !== b;
  }
}

export type RunResult = { samples: Sample[]; fault: { line: number; what: string } | null };

export function execute(g: Cfg, rnd: () => number, maxSteps: number): RunResult {
  const env = g.vars.map(() => 0);
  const samples: Sample[] = [];
  let at = g.entry;
  for (let k = 0; k < maxSteps; k++) {
    samples.push({ node: at, env: env.slice() });
    const outs = g.edges.filter((e) => e.from === at);
    if (!outs.length) break;
    let moved = false;
    for (const e of outs) {
      try {
        if (e.act.k === "assign") env[e.act.v] = evalC(e.act.e, env, rnd);
        else if (e.act.k === "assume" || e.act.k === "assert") {
          const ok = holds(e.act.c, evalC(e.act.c.a, env, rnd), evalC(e.act.c.b, env, rnd));
          if (!ok && e.act.k === "assert") return { samples, fault: { line: e.line, what: "assertion fails" } };
          if (!ok) continue;
        }
      } catch (x) {
        if (x instanceof Fault) return { samples, fault: { line: e.line, what: x.message } };
        throw x;
      }
      at = e.to;
      moved = true;
      break;
    }
    if (!moved) break;
  }
  return { samples, fault: null };
}

export function makeRandom(seed: number): () => number {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
