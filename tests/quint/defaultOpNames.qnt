module defaultOpNames {
  var n: int
  action myInit = n' = 0
  action myStep = n' = (n + 1) % 3
  val inv = n < 3
}
