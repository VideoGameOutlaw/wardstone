// Draws docs/hero.svg with the page's own drawing code:
//   node --experimental-strip-types scripts/hero.ts
import { readFileSync, writeFileSync } from "node:fs";
import { chooseView, drawChart } from "../web/src/chart.ts";
import { EXAMPLES } from "../web/src/examples.ts";
import { solve } from "../web/src/fixpoint.ts";
import { execute, makeRandom, parse } from "../web/src/lang.ts";
import { drawPlan } from "../web/src/plan.ts";

class Node {
  kids: Node[] = [];
  attrs = new Map<string, string>();
  style: Record<string, string> = {};
  textContent = "";
  tag: string;
  constructor(tag: string) { this.tag = tag; }
  setAttribute(k: string, v: string): void { this.attrs.set(k, v); }
  append(...c: Node[]): void { this.kids.push(...c); }
  replaceChildren(): void { this.kids = []; }
  addEventListener(): void { /* static picture */ }
  out(): string {
    if (this.tag === "title") return "";
    const esc = (s: string): string => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/"/g, "&quot;");
    const a = [...this.attrs].filter(([k]) => !/^(tabindex|role|aria|data)/.test(k)).map(([k, v]) => ` ${k}="${esc(v)}"`).join("");
    return `<${this.tag}${a}>${esc(this.textContent)}${this.kids.map((c) => c.out()).join("")}</${this.tag}>`;
  }
}
(globalThis as unknown as { document: unknown }).document = { createElementNS: (_: string, t: string) => new Node(t), activeElement: null };

const g = parse(EXAMPLES[0]!.text);
const res = solve(g, { relational: true, delay: 1, narrow: 2 });
const samples: number[][][] = g.nodes.map(() => []);
const rnd = makeRandom(20);
for (let k = 0; k < 120; k++) for (const s of execute(g, rnd, 400).samples) samples[s.node]!.push(s.env);
const k = res.steps.findIndex((s) => s.phase === "widen");
const step = res.steps[k]!;
const plan = new Node("svg"), chart = new Node("svg");
drawPlan(plan as unknown as SVGSVGElement, g, step.states, step.node, step.node, () => undefined);
const x = g.vars.indexOf("i"), y = g.vars.indexOf("n");
const view = chooseView(res.steps.map((s) => s.states[step.node]!), samples[step.node]!, x, y);
drawChart(chart as unknown as SVGSVGElement, { before: step.before, now: step.after, samples: samples[step.node]!, x, y, names: g.vars, view, phase: "widen" });
let css = readFileSync(new URL("../web/style.css", import.meta.url), "utf8");
const vars = new Map([...css.matchAll(/--([a-z]+):\s*([^;]+);/g)].map((m) => [m[1]!, m[2]!]));
css = css.split("\n").filter((l) => /^\.(sheet|grid|axis|tick|axis-name|ward|passage|arrowhead|room|peg)/.test(l) && !l.startsWith(".sheets")).join("\n").replace(/var\(--([a-z]+)\)/g, (_, n: string) => vars.get(n) ?? "");
const [, , , ph] = (plan.attrs.get("viewBox") ?? "0 0 344 344").split(" ").map(Number);
const H = Math.max(480, (ph ?? 400) + 40);
const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 980 ${H}" width="980" height="${H}"><style>${css}</style><rect width="980" height="${H}" fill="#eee3c8"/>` +
  `<svg x="20" y="20" width="344" height="${ph}" viewBox="${plan.attrs.get("viewBox")}">${plan.kids.map((c) => c.out()).join("")}</svg>` +
  `<svg x="400" y="20" width="${Math.min(560, H - 40)}" height="${Math.min(560, H - 40)}" viewBox="0 0 344 344">${chart.kids.map((c) => c.out()).join("")}</svg></svg>\n`;
writeFileSync(new URL("../docs/hero.svg", import.meta.url), svg);
