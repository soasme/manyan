module violateOnFive {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  val inv = n < 5
}
