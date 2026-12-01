export default {
  testDir: ".",
  testMatch: "browser.spec.ts",
  use: { baseURL: "http://127.0.0.1:8123" },
  webServer: { command: "python3 -m http.server 8123", cwd: "..", url: "http://127.0.0.1:8123" },
};
