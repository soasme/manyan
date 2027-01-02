module tlcCounter {
  var n: int
  action init = n' = 0
  action step = n' = (n + 1) % 4
  val inv = n >= 0 and n < 4
}
