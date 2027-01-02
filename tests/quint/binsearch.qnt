module BinSearch {
  var lo: int
  var hi: int
  action init = all { lo' = 0, hi' = 10 }
  action step = any {
    all { lo < hi, lo' = lo + 1, hi' = hi },
    all { lo < hi, hi' = hi - 1, lo' = lo },
  }
  val Postcondition = lo <= hi
}
