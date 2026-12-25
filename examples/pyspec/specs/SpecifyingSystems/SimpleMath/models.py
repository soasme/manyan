"""The models of the Examples' .cfg files of the same names."""

model("SimpleMath", module="SimpleMath",
      constants={n: ModelValue(n) for n in "abcdefg"})
