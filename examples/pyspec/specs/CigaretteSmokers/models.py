"""The models of the Examples' .cfg files of the same names."""

model("CigaretteSmokers", module="CigaretteSmokers", specification="Spec", invariants=["TypeOK", "AtMostOne"],
      constants={"Ingredients": {ModelValue("matches"), ModelValue("paper"), ModelValue("tobacco")},
                 "Offers": {{ModelValue("matches"), ModelValue("paper")}, {ModelValue("matches"), ModelValue("tobacco")}, {ModelValue("paper"), ModelValue("tobacco")}}})
