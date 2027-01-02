module weakFairness {
  var done: bool
  action init = done' = false
  action step = all { not(done), done' = true }
  action stutter = done' = done
  action next = any { step, stutter }
  temporal notDoneLeadsToDone = (not(done)).leadsTo(done)
}
