"""The models of the Examples' .cfg files of the same names."""

model("ACP_SB_TLC", module="ACP_SB_TLC", specification="Spec", check_deadlock=False,
      constants={"participants": {ModelValue("p0"), ModelValue("p1"), ModelValue("p2")},
                 "waiting": ModelValue("waiting"), "notsent": ModelValue("notsent"), "undecided": ModelValue("undecided"), "commit": ModelValue("commit"), "abort": ModelValue("abort"), "yes": ModelValue("yes"), "no": ModelValue("no")})

model("ACP_NB_TLC", module="ACP_NB_TLC", specification="SpecNB",
      properties=["AC1", "AC2", "AC3_1", "AC4_alt", "AC3_2", "AC5"], check_deadlock=False,
      constants={"participants": {ModelValue("p0"), ModelValue("p1")},
                 "waiting": ModelValue("waiting"), "notsent": ModelValue("notsent"), "undecided": ModelValue("undecided"), "commit": ModelValue("commit"), "abort": ModelValue("abort"), "yes": ModelValue("yes"), "no": ModelValue("no")})

model("ACP_NB_WRONG_TLC", module="ACP_NB_WRONG_TLC", specification="SpecNB", properties=["AC1"],
      check_deadlock=False, constants={"participants": {ModelValue("p0"), ModelValue("p1")},
                 "waiting": ModelValue("waiting"), "notsent": ModelValue("notsent"), "undecided": ModelValue("undecided"), "commit": ModelValue("commit"), "abort": ModelValue("abort"), "yes": ModelValue("yes"), "timeout": ModelValue("timeout"), "no": ModelValue("no")})
