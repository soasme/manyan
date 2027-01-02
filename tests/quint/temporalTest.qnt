module temporalTest {
  var n: int
  action init = n' = 0
  action step = n' = if (n == 0) 1 else 0
  temporal eventuallyOne = eventually(n <= 1)
  temporal eventuallyZero = eventually(n == 7)
}
