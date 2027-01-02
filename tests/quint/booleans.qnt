module booleans {
  var a: bool
  var b: bool
  action init = all { a' = true, b' = false }
  action step = all { a' = not(a), b' = not(b) }
  val inv = a != b
}
