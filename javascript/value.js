// TLA+ values in JavaScript.

// A value in manyan's JSON made JavaScript's: a set a Set and a function
// that is not a record a Map.
export function decode(x) {
  if (Array.isArray(x)) return x.map(decode);
  if (x === null || typeof x !== "object" || "#tla" in x) return x;
  if ("#set" in x) return new Set(x["#set"].map(decode));
  if ("#map" in x) return new Map(x["#map"].map(([k, v]) => [decode(k), decode(v)]));
  return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, decode(v)]));
}

// Whether a and b are the same value, a Set or Map in any order.
export function equal(a, b) {
  if (a === b) return true;
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (Array.isArray(a)) return Array.isArray(b) && a.length === b.length && a.every((x, i) => equal(x, b[i]));
  if (a instanceof Set) return b instanceof Set && a.size === b.size && [...a].every((x) => [...b].some((y) => equal(x, y)));
  if (a instanceof Map) {
    return b instanceof Map && a.size === b.size && [...a].every(([k, v]) => [...b].some(([l, w]) => equal(k, l) && equal(v, w)));
  }
  if (Array.isArray(b) || b instanceof Set || b instanceof Map) return false;
  const keys = Object.keys(a);
  return keys.length === Object.keys(b).length && keys.every((k) => k in b && equal(a[k], b[k]));
}
