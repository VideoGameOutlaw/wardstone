// Recorded output of the C++ tool, produced by scripts/record.py.
type Alarm = { kind: string; verdict: string; line: number; col: number; message: string; detail: string; path: string[]; facts: string[]; necessary: string[]; witness: number[] | null };
type Report = { name: string; source: string; checks: number; proved: number; alarms: Alarm[]; certificate: string };

function node(tag: string, cls: string, text = ""): HTMLElement {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text) e.textContent = text;
  return e;
}

export async function showReports(host: HTMLElement): Promise<void> {
  let data: Report[];
  try {
    const r = await fetch("reports.json");
    if (!r.ok) throw new Error(String(r.status));
    data = (await r.json()) as Report[];
  } catch {
    host.replaceChildren(node("p", "", "The recorded reports could not be loaded. Serve this folder over HTTP to see them."));
    return;
  }
  const label = node("label", "field", "Program");
  const sel = document.createElement("select");
  data.forEach((d) => sel.append(new Option(d.name)));
  label.append(sel);
  const out = node("div", "report");
  const draw = (): void => {
    const d = data[sel.selectedIndex]!;
    out.replaceChildren();
    out.append(node("p", "tally", `${d.proved} of ${d.checks} checks proved. ${d.certificate}`));
    const ol = node("ol", "listing");
    d.source.replace(/\n$/, "").split("\n").forEach((t, i) => {
      const here = d.alarms.filter((a) => a.line === i + 1);
      const li = node("li", here.length ? `marked ${here[0]!.verdict}` : "");
      li.append(node("code", "", t || " "));
      for (const a of here) {
        const box = node("div", `seal ${a.verdict}`);
        box.append(node("strong", "", `${a.verdict}: ${a.message}`));
        if (a.detail) box.append(node("span", "", a.detail));
        for (const p of a.path) box.append(node("span", "", `path — ${p}`));
        for (const p of a.facts) box.append(node("span", "", `value — ${p}`));
        for (const p of a.necessary) box.append(node("span", "", `necessary — ${p}`));
        li.append(box);
      }
      ol.append(li);
    });
    out.append(ol);
  };
  sel.addEventListener("change", draw);
  host.replaceChildren(label, out);
  draw();
}
