module structures {
  var s: Set[int]
  var m: str -> int
  var r: { a: int, b: str }
  var t: (int, bool)
  var l: List[int]
  action init = all {
    s' = Set(),
    m' = Map("x" -> 0),
    r' = { a: 0, b: "zero" },
    t' = (0, false),
    l' = [],
  }
  action step = all {
    s' = s.union(Set(s.size())),
    m' = m.put("x", m.get("x") + 2),
    r' = { a: r.a + 1, b: if (r.a % 2 == 0) "odd" else "even" },
    t' = (t._1 + 1, not(t._2)),
    l' = l.append(l.length()),
  }
  val inv = s.size() < 3
}
