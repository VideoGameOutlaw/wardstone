import { showItv, type State } from "./domains.ts";
import { solve, type Result, type Step } from "./fixpoint.ts";
import { execute, makeRandom, parse, SyntaxFault, type Cfg } from "./lang.ts";
import { chooseView, drawChart, type View } from "./chart.ts";
import { drawPlan, roomLabel } from "./plan.ts";
import { EXAMPLES } from "./examples.ts";
import { showReports } from "./reports.ts";

const $ = <T extends Element>(id: string): T => {
  const e = document.getElementById(id);
  if (!e) throw new Error(`missing #${id}`);
  return e as unknown as T;
};

const source = $<HTMLTextAreaElement>("source");
const pickEx = $<HTMLSelectElement>("example");
const domain = $<HTMLSelectElement>("domain");
const delay = $<HTMLSelectElement>("delay");
const narrow = $<HTMLSelectElement>("narrow");
const slider = $<HTMLInputElement>("step");
const message = $<HTMLElement>("message");
const sentence = $<HTMLElement>("sentence");
const axisX = $<HTMLSelectElement>("axis-x");
const axisY = $<HTMLSelectElement>("axis-y");
const playBtn = $<HTMLButtonElement>("play");

let g: Cfg | null = null;
let res: Result | null = null;
let samples: number[][][] = [];
let faults: { line: number; what: string }[] = [];
let at = 0;
let selected = -1;
let follow = true;
let timer = 0;
let views = new Map<string, View>();

function stop(): void {
  if (timer) window.clearInterval(timer);
  timer = 0;
  playBtn.textContent = "Play";
}

function build(): void {
  stop();
  try {
    g = parse(source.value);
  } catch (e) {
    if (!(e instanceof SyntaxFault)) throw e;
    message.textContent = `Line ${e.line}: ${e.message}. The drawings still show the last valid program.`;
    message.className = "bad";
    return;
  }
  message.textContent = "";
  message.className = "";
  res = solve(g, { relational: domain.value === "octagon", delay: Number(delay.value), narrow: Number(narrow.value) });
  const rnd = makeRandom(20);
  samples = g.nodes.map(() => []);
  const fs = new Map<string, { line: number; what: string }>();
  for (let k = 0; k < 120; k++) {
    const r = execute(g, rnd, 400);
    for (const s of r.samples) if (samples[s.node]!.length < 600) samples[s.node]!.push(s.env);
    if (r.fault) fs.set(`${r.fault.line}${r.fault.what}`, r.fault);
  }
  faults = [...fs.values()];
  views = new Map();
  const names = g.vars.length ? g.vars : ["(no variables)"];
  for (const [sel, dflt] of [[axisX, 0], [axisY, Math.min(1, names.length - 1)]] as const) {
    const old = sel.selectedIndex;
    sel.replaceChildren(...names.map((n, i) => new Option(n, String(i))));
    sel.selectedIndex = old >= 0 && old < names.length && sel.dataset["touched"] ? old : dflt;
  }
  slider.max = String(res.steps.length - 1);
  // Open on the first widening or the last step: something worth seeing.
  const w = res.steps.findIndex((s) => s.phase === "widen");
  at = w >= 0 ? w : res.steps.length - 1;
  follow = true;
  selected = res.steps[at]!.node;
  show();
  showFindings();
}

function say(s: Step): string {
  if (!g) return "";
  const where = `“${roomLabel(g, s.node)}”`;
  switch (s.phase) {
    case "start": return `Every run enters by the gate with all variables 0.`;
    case "compute": return `Pass ${s.pass}: the ward at ${where} is computed from the rooms that lead to it.`;
    case "join": return `Pass ${s.pass}: a new ward arrives at ${where}; the two are joined.`;
    case "widen": return `Pass ${s.pass}: ${where} grew again, so every wall that moved is pushed out as far as it can go (widening).`;
    case "stable": return `Pass ${s.pass}: what arrives at ${where} is already inside the ward. The loop is closed.`;
    case "narrow": return `Pass ${s.pass}: the ward at ${where} is drawn in to what its entrances can deliver (narrowing).`;
    case "done": return `Finished after ${s.pass} passes. No step changes any ward.`;
  }
}

function show(): void {
  if (!g || !res) return;
  const s = res.steps[at]!;
  if (follow) selected = s.node;
  slider.value = String(at);
  slider.setAttribute("aria-valuetext", `step ${at + 1} of ${res.steps.length}`);
  $<HTMLElement>("count").textContent = `${at + 1} / ${res.steps.length}`;
  sentence.textContent = say(s);
  drawPlan($<SVGSVGElement>("plan"), g, s.states, s.node, selected, (id) => { selected = id; follow = false; show(); });
  const st = s.states[selected]!;
  const x = Math.max(0, axisX.selectedIndex), y = Math.max(0, axisY.selectedIndex);
  if (g.vars.length) {
    const key = `${selected}:${x}:${y}`;
    let v = views.get(key);
    if (!v) { v = chooseView(res.steps.map((q) => q.states[selected]!), samples[selected]!, x, y); views.set(key, v); }
    const old = s.node === selected && (s.phase === "widen" || s.phase === "join" || s.phase === "narrow") ? s.before : null;
    drawChart($<SVGSVGElement>("chart"), { before: old, now: st, samples: samples[selected]!, x, y, names: g.vars, view: v, phase: s.node === selected ? s.phase : "" });
  } else $<SVGSVGElement>("chart").replaceChildren();
  $<HTMLElement>("where").textContent = roomLabel(g, selected);
  table(st);
}

function table(s0: State): void {
  if (!g) return;
  const body = $<HTMLElement>("bounds");
  const s = s0.clone();
  s.close();
  body.replaceChildren();
  const row = (a: string, b: string): void => {
    const tr = document.createElement("tr");
    const th = document.createElement("th");
    th.scope = "row";
    th.textContent = a;
    const td = document.createElement("td");
    td.textContent = b;
    tr.append(th, td);
    body.append(tr);
  };
  if (s.bottom) { row("state", "not reached"); return; }
  g.vars.forEach((n, v) => row(n, showItv(s.range(v))));
  for (const c of s.constraints(g.vars)) row("relation", c.replace("<=", "≤").replaceAll("-", "−"));
  const pegs = samples[selected]!;
  const out = pegs.filter((e) => !s.contains(e)).length;
  row("pegs inside", `${pegs.length - out} of ${pegs.length}`);
}

function showFindings(): void {
  if (!res) return;
  const list = $<HTMLElement>("findings");
  list.replaceChildren();
  const add = (cls: string, text: string): void => {
    const li = document.createElement("li");
    li.className = cls;
    li.textContent = text;
    list.append(li);
  };
  if (res.asserts) add(res.proved === res.asserts ? "sealed" : "open", `${res.proved} of ${res.asserts} assertions proved`);
  for (const i of res.issues) {
    const real = faults.some((f) => f.line === i.line && (i.what.startsWith(f.what) || (f.what === "assertion fails" && i.what.startsWith("assertion"))));
    add(real ? "breach" : "open", `line ${i.line}: ${i.what}${real ? " (a sampled run really fails here)" : ""}`);
  }
  if (!res.issues.length) add("sealed", "no possible error");
}

function go(k: number): void {
  if (!res) return;
  at = Math.max(0, Math.min(res.steps.length - 1, k));
  follow = true;
  show();
}

EXAMPLES.forEach((e, i) => pickEx.append(new Option(e.name, String(i))));
pickEx.addEventListener("change", () => {
  const e = EXAMPLES[pickEx.selectedIndex]!;
  source.value = e.text;
  if (e.domain) domain.value = e.domain;
  delete axisX.dataset["touched"];
  delete axisY.dataset["touched"];
  build();
});
let pending = 0;
source.addEventListener("input", () => { window.clearTimeout(pending); pending = window.setTimeout(build, 300); });
for (const s of [domain, delay, narrow]) s.addEventListener("change", build);
for (const s of [axisX, axisY]) s.addEventListener("change", () => { s.dataset["touched"] = "1"; show(); });
slider.addEventListener("input", () => { stop(); go(Number(slider.value)); });
$("first").addEventListener("click", () => { stop(); go(0); });
$("prev").addEventListener("click", () => { stop(); go(at - 1); });
$("next").addEventListener("click", () => { stop(); go(at + 1); });
$("last").addEventListener("click", () => { stop(); go(1e9); });
playBtn.addEventListener("click", () => {
  if (timer) { stop(); return; }
  if (res && at >= res.steps.length - 1) go(0);
  playBtn.textContent = "Pause";
  timer = window.setInterval(() => { if (!res || at >= res.steps.length - 1) stop(); else go(at + 1); }, 900);
});
source.value = EXAMPLES[0]!.text;
domain.value = EXAMPLES[0]!.domain ?? "octagon";
build();
void showReports($("reports"));
