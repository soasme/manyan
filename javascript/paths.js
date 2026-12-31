// The path from top, with the / that engine.js splits on, whatever the
// platform's separator: api is node:path, or its win32.
export const slash = (api, top, path) => api.relative(top, path).split(api.sep).join("/");
