"""The models of the Examples' .cfg files of the same names."""

model("MCDisruptor_SPMC", module="MCDisruptor_SPMC", specification="Spec", invariants=["TypeOk", "NoDataRaces"], properties=["Liveliness"],
      constraints=["StateConstraint"], check_deadlock=False,
      constants={"MaxPublished": 10, "Writers": {ModelValue("w")},
                 "Readers": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, "Size": 4,
                 "NULL": ModelValue("NULL")})

model("MCDisruptor_MPMC", module="MCDisruptor_MPMC", specification="Spec", invariants=["TypeOk", "NoDataRaces"],
      constraints=["StateConstraint"], check_deadlock=False,
      constants={"MaxPublished": 10, "Writers": {ModelValue("w1"), ModelValue("w2")},
                 "Readers": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, "Size": 4,
                 "NULL": ModelValue("NULL")})

model("MCDisruptor_MPMC_liveliness", module="MCDisruptor_MPMC", specification="Spec", invariants=["TypeOk", "NoDataRaces"], properties=["Liveliness"],
      constraints=["StateConstraint"], check_deadlock=False,
      constants={"MaxPublished": 10, "Writers": {ModelValue("w1"), ModelValue("w2")},
                 "Readers": {ModelValue("r1"), ModelValue("r2")}, "Size": 4,
                 "NULL": ModelValue("NULL")})
