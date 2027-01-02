module choice {
  var s: Set[Set[int]]
  var x: int
  action init = all { s' = Set(Set(1), Set(2, 3)), x' = 0 }
  action step = {
    nondet k = Set(1, 2, 3).oneOf()
    all {
      s' = s.union(Set(Set(k))),
      x' = x + k,
    }
  }
  val inv = x < 7
}
