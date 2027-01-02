module inductive {
  var n: int
  action init = n' = 0
  action step = n' = (n + 1) % 3
  val inv = n >= 0 and n < 3
}
