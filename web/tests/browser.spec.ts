// Run in CI only: npx playwright test -c tests/playwright.config.ts
import { expect, test } from "@playwright/test";

for (const width of [375, 1024]) {
  test(`page works at ${width}px`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(e.message));
    await page.setViewportSize({ width, height: 800 });
    await page.goto("/");
    await expect(page.locator("#plan .room")).not.toHaveCount(0);
    await expect(page.locator("#chart .peg")).not.toHaveCount(0);
    await expect(page.locator("#reports .listing li")).not.toHaveCount(0);
    for (const s of ["#plan", "#chart"]) {
      const b = await page.locator(s).boundingBox();
      expect(b!.width).toBeGreaterThan(250);
      expect(b!.height).toBeGreaterThan(200);
    }
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth)).toBe(true);
    const before = await page.locator("#count").textContent();
    await page.locator("#next").focus();
    await page.keyboard.press("Enter");
    expect(await page.locator("#count").textContent()).not.toBe(before);
    await page.locator("#plan .room").nth(1).focus();
    await page.keyboard.press("Enter");
    await expect(page.locator("#plan .room.selected")).toHaveCount(1);
    await page.locator("#source").fill("int x = 0;\nwhile (x < 5) { x = x + 1; }\n");
    await expect(page.locator("#findings li")).not.toHaveCount(0);
    expect(errors).toEqual([]);
  });
}
