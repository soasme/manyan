module deadlock {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
}
