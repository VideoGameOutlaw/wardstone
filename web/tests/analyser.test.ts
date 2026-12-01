import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { State } from "../src/domains.ts";
import { EXAMPLES } from "../src/examples.ts";
import { solve, transfer } from "../src/fixpoint.ts";
import { execute, makeRandom, parse, SyntaxFault } from "../src/lang.ts";
import { clip, ward } from "../src/chart.ts";
import { PROGRAMS } from "./programs.ts";

const all = [...EXAMPLES, ...PROGRAMS];

function randomProgram(seed: number): string {
  const r = makeRandom(seed);
  const pick = <T>(xs: T[]): T => xs[Math.floor(r() * xs.length)]!;
  const v = (): string => pick(["a", "b", "c", "d"]);
  const num = (): string => String(Math.floor(r() * 21) - 6);
  const expr = (d: number): string => (d <= 0 || r() < 0.3 ? (r() < 0.6 ? v() : num()) : `(${expr(d - 1)} ${pick(["+", "-", "+", "-", "*", "/", "%"])} ${expr(d - 1)})`);
  const cond = (): string => `${expr(1)} ${pick(["<", "<=", ">", ">=", "==", "!="])} ${expr(1)}`;
  let k = 0;
  let budget = 14;
  const stmt = (d: number): string => {
    const x = r();
    if (budget-- <= 0) return "";
    if (d > 0 && x < 0.2) return `if (${cond()}) { ${stmt(d - 1)} ${stmt(d - 1)} } else { ${stmt(d - 1)} }\n`;
    if (d > 0 && x < 0.4 && k++ < 2) return `while (${cond()}) { ${stmt(d - 1)} ${stmt(d - 1)} }\n`;
    if (x < 0.5) return `${v()} = input(${-Math.floor(r() * 9)}, ${Math.floor(r() * 30)});\n`;
    if (x < 0.55) return `assume(${cond()});\n`;
    return `${v()} = ${expr(2)};\n`;
  };
  let s = "int a = input(-5, 9);\nint b = 3;\nint c = 0;\nint d = a;\n";
  for (let i = 0; i < 6; i++) s += stmt(2);
  return s;
}

test("every sampled state lies inside its invariant, for both domains and all settings", () => {
  let points = 0;
  let faults = 0;
  for (let seed = 1; seed <= 800; seed++) {
    const g = parse(seed <= all.length ? all[seed - 1]!.text : randomProgram(seed));
    for (const relational of [false, true]) {
      const res = solve(g, { relational, delay: seed % 4, narrow: seed % 3 });
      const rnd = makeRandom(seed);
      for (let k = 0; k < 12; k++) {
        const run = execute(g, rnd, 150);
        for (const s of run.samples) {
          points++;
          assert.ok(res.states[s.node]!.contains(s.env), `seed ${seed} node ${s.node} env ${s.env}`);
        }
        if (run.fault) {
          faults++;
          assert.ok(res.issues.some((i) => i.line === run.fault!.line && i.what.startsWith(run.fault!.what === "assertion fails" ? "assertion" : run.fault!.what)), `seed ${seed}: fault at line ${run.fault.line} (${run.fault.what}) has no alarm`);
        }
      }
    }
  }
  assert.ok(points > 100000, `${points} points`);
  assert.ok(faults > 100, `${faults} faults`);
});

test("the result is a post-fixpoint: no edge leads out of any ward", () => {
  for (let seed = 1; seed <= 300; seed++) {
    const g = parse(seed <= all.length ? all[seed - 1]!.text : randomProgram(seed));
    const res = solve(g, { relational: true, delay: seed % 3, narrow: seed % 3 });
    for (const e of g.edges) {
      const s = res.states[e.from]!.clone();
      s.close();
      const t = res.states[e.to]!.clone();
      t.close();
      const image = transfer(e, s, null);
      // Exact inclusion can miss by the closure of an unclosed head; intervals must hold.
      if (!image.bottom) g.vars.forEach((_, v) => assert.ok(!t.bottom && t.range(v).lo <= image.range(v).lo && image.range(v).hi <= t.range(v).hi, `seed ${seed} edge ${e.from}->${e.to}`));
    }
    assert.equal(res.steps[res.steps.length - 1]!.phase, "done");
  }
});

test("final intervals agree with the C++ analyser", () => {
  type Ref = { name: string; text: string; interval: Record<string, { lo: string; hi: string }>; octagon: Record<string, { lo: string; hi: string }> };
  const ref = JSON.parse(readFileSync(new URL("./reference.json", import.meta.url), "utf8")) as Ref[];
  assert.equal(ref.length, all.length);
  let same = 0, total = 0;
  const diffs: string[] = [];
  ref.forEach((r, i) => {
    assert.equal(r.text, all[i]!.text, "reference is out of date: run scripts/record.py");
    const g = parse(r.text);
    for (const dom of ["interval", "octagon"] as const) {
      const s = solve(g, { relational: dom === "octagon", delay: 1, narrow: 2 }).states[g.exit]!.clone();
      s.close();
      g.vars.forEach((v, k) => {
        const a = s.range(k), b = r[dom][v];
        total++;
        if (b && String(a.lo) === b.lo && String(a.hi) === b.hi) same++;
        else diffs.push(`${r.name}/${dom}/${v}: page [${a.lo}, ${a.hi}], tool ${b ? `[${b.lo}, ${b.hi}]` : "none"}`);
      });
    }
  });
  assert.deepEqual(diffs, KNOWN, `${same} of ${total} equal`);
});
// Places where the two analysers legitimately differ.
const KNOWN: string[] = [];

test("the examples show what they claim", () => {
  const run = (name: string, relational: boolean): ReturnType<typeof solve> => solve(parse(EXAMPLES.find((e) => e.name === name)!.text), { relational, delay: 1, narrow: 2 });
  const oct = run("Two counters", true), box = run("Two counters", false);
  assert.equal(oct.proved, 2);
  assert.ok(box.proved < 2);
  assert.ok(oct.steps.some((s) => s.phase === "widen") && run("A simple loop", false).steps.some((s) => s.phase === "narrow"));
  assert.equal(run("A simple loop", false).proved, 2);
  assert.equal(run("Absolute difference", true).proved, 2);
  assert.ok(run("A real overflow", false).issues.some((i) => i.what.startsWith("signed overflow")));
  assert.ok(run("Division guarded too late", true).issues.some((i) => i.what === "division by zero" && i.line === 2));
});

test("octagon drawing is the exact polygon", () => {
  const s = State.entry(2, true);
  const t = s.assign(0, { k: "input", lo: 0, hi: 10 }, null, 1).assign(1, { k: "var", v: 0 }, null, 1);
  const p = ward(t, 0, 1, { x: { lo: -5, hi: 20 }, y: { lo: -5, hi: 20 } });
  for (const [x, y] of p) assert.ok(Math.abs(x - y) < 1e-6 && x >= -1e-6 && x <= 10 + 1e-6);
  assert.equal(clip([[0, 0], [4, 0], [4, 4], [0, 4]], 1, 1, 4).length, 3);
});

test("the parser reports faults with lines", () => {
  const bad: [string, number, RegExp][] = [["int x = ;", 1, /unexpected/], ["int x = 1;\ny = 2;", 2, /not declared/], ["int x = 1;\n\nwhile (x) {}", 3, /comparison/], ["int x = input(3, 1);", 1, /a <= b/], ["int x = 99999999999;", 1, /fit/], ["int x = 1; int x = 2;", 1, /twice/], ["while (1 < 2) {", 1, /missing/]];
  for (const [src, line, re] of bad) assert.throws(() => parse(src), (e: unknown) => e instanceof SyntaxFault && e.line === line && re.test(e.message), src);
});
