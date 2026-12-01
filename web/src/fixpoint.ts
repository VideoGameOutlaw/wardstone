// The iteration, recorded step by step so that the page can replay it.
import { State, type Issue } from "./domains.ts";
import type { Cfg, Edge } from "./lang.ts";

export type Phase = "start" | "compute" | "join" | "widen" | "stable" | "narrow" | "done";
export type Step = { node: number; phase: Phase; pass: number; before: State; offer: State; after: State; states: State[] };
export type Options = { relational: boolean; delay: number; narrow: number };
export type Result = { steps: Step[]; states: State[]; issues: Issue[]; proved: number; asserts: number; passes: number };

export function transfer(e: Edge, s: State, issues: Issue[] | null): State {
  if (s.bottom) return s;
  switch (e.act.k) {
    case "skip": return s;
    case "assign": return s.assign(e.act.v, e.act.e, issues, e.line);
    case "assume":
      if (issues) { s.eval(e.act.c.a, issues, e.line); s.eval(e.act.c.b, issues, e.line); }
      return s.assume(e.act.c);
    case "assert":
      if (issues) { s.eval(e.act.c.a, issues, e.line); s.eval(e.act.c.b, issues, e.line); if (!s.proves(e.act.c)) issues.push({ line: e.line, what: "assertion not proved" }); }
      return s.assume(e.act.c);
  }
}

export function solve(g: Cfg, o: Options): Result {
  const n = g.vars.length;
  const states = g.nodes.map(() => State.none(n, o.relational));
  const steps: Step[] = [];
  const entry = State.entry(n, o.relational);
  states[g.entry] = entry;
  const snap = (): State[] => states.slice();
  steps.push({ node: g.entry, phase: "start", pass: 0, before: State.none(n, o.relational), offer: entry, after: entry, states: snap() });
  const incoming = (v: number): State => {
    let s = v === g.entry ? entry : State.none(n, o.relational);
    for (const e of g.edges) if (e.to === v) s = s.join(transfer(e, states[e.from]!, null));
    return s;
  };
  let passes = 0;
  // The last room of a loop body: rooms are numbered in source order and the exit comes next.
  const bodyEnd = (h: number): number => Math.max(...g.edges.filter((e) => e.from === h).map((e) => e.to)) - 1;

  const visit = (from: number, to: number): void => {
    for (let v = from; v <= to; v++) {
      if (g.nodes[v]!.loop) { component(v, bodyEnd(v)); v = bodyEnd(v); }
      else if (v !== g.entry) room(v);
    }
  };
  const room = (v: number): void => {
    const before = states[v]!;
    const offer = incoming(v);
    if (offer.leq(before) && before.leq(offer)) return;
    states[v] = offer;
    const phase: Phase = !before.bottom && offer.leq(before) ? "narrow" : "compute";
    steps.push({ node: v, phase, pass: passes, before, offer, after: offer, states: snap() });
  };
  // Ascending iteration with delayed widening, then checked narrowing, before anything after the loop.
  const component = (h: number, end: number): void => {
    for (let v = h; v <= end; v++) states[v] = State.none(n, o.relational);
    for (let it = 0; it < 120; it++) {
      const before = states[h]!;
      const offer = incoming(h);
      if (offer.leq(before)) {
        if (!before.bottom) steps.push({ node: h, phase: "stable", pass: passes, before, offer, after: before, states: snap() });
        break;
      }
      passes++;
      const wide = it > o.delay;
      const after = wide ? before.widen(before.join(offer)) : before.join(offer);
      states[h] = after;
      steps.push({ node: h, phase: before.bottom ? "compute" : wide ? "widen" : "join", pass: passes, before, offer, after, states: snap() });
      visit(h + 1, end);
    }
    for (let k = 0; k < o.narrow; k++) {
      const before = states[h]!;
      const closed = before.clone();
      closed.close();
      const offer = incoming(h);
      if (!offer.leq(closed) || closed.leq(offer)) break;
      const keep = states.slice();
      const mark = steps.length;
      passes++;
      states[h] = offer;
      steps.push({ node: h, phase: "narrow", pass: passes, before, offer, after: offer, states: snap() });
      visit(h + 1, end);
      if (!incoming(h).leq(offer)) { // not a post-fixpoint: go back
        keep.forEach((s, i) => (states[i] = s));
        steps.length = mark;
        break;
      }
    }
  };
  visit(0, g.nodes.length - 1);
  const issues: Issue[] = [];
  let asserts = 0, proved = 0;
  for (const e of g.edges) {
    const s = states[e.from]!.clone();
    s.close();
    if (s.bottom) continue;
    if (e.act.k === "assert") { asserts++; if (s.proves(e.act.c)) proved++; }
    transfer(e, s, issues);
  }
  const uniq = [...new Map(issues.map((i) => [`${i.line}:${i.what}`, i])).values()];
  const last = steps[steps.length - 1]!;
  steps.push({ node: g.exit, phase: "done", pass: passes, before: last.after, offer: states[g.exit]!, after: states[g.exit]!, states: snap() });
  return { steps, states, issues: uniq, proved, asserts, passes };
}
