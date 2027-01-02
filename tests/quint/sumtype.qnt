module sumtype {
  type Light = Red | Green(int) | Yellow({ wait: int })
  var l: Light
  var count: int
  action init = all { l' = Red, count' = 0 }
  action step = all {
    count' = count + 1,
    l' = match l {
      | Red => Green(count)
      | Green(n) => Yellow({ wait: n + 1 })
      | Yellow(r) => if (r.wait > 3) Red else Green(r.wait)
    },
  }
  val inv = count < 6
}
