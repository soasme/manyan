module properties {
  var n: int
  action init = n' = 0
  action step = n' = (n + 1) % 5
  val nonNegative = n >= 0
  val belowFive = n < 5
  val two = n != 2
}
