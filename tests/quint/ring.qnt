module ring {
  pure val N = 4
  pure val Nodes = 0.to(N - 1)

  var active: int -> bool
  var color: int -> str
  var pos: int
  var tokenColor: str

  action init = all {
    active' = Nodes.mapBy(i => i % 2 == 0),
    color' = Nodes.mapBy(i => "white"),
    pos' = 0,
    tokenColor' = "white",
  }

  action activate(i) = all {
    not(active.get(i)),
    active' = active.set(i, true),
    color' = color.set(i, "black"),
    pos' = pos,
    tokenColor' = tokenColor,
  }

  action deactivate(i) = all {
    active.get(i),
    active' = active.set(i, false),
    color' = color,
    pos' = pos,
    tokenColor' = tokenColor,
  }

  action pass = all {
    not(active.get(pos)),
    pos' = (pos + 1) % N,
    tokenColor' = if (color.get(pos) == "black") "black" else tokenColor,
    color' = color.set(pos, "white"),
    active' = active,
  }

  action step = any {
    nondet i = Nodes.oneOf()
    activate(i),
    nondet j = Nodes.oneOf()
    deactivate(j),
    pass,
  }

  val allIdle = Nodes.forall(i => not(active.get(i)))
  val blackCount = Nodes.filter(i => color.get(i) == "black").size()
  val inv = blackCount < 3
  val typeOk = Nodes.forall(i => color.get(i) == "white" or color.get(i) == "black")
}
