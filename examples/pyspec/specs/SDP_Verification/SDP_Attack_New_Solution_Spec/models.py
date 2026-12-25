"""The models of the Examples' .cfg files of the same names."""

model("MC", module="MC", specification="FairSpec", invariants=["SPASafeLaw", "DataAccessSafeLaw"],
      properties=["SPA_AvailableProperty", "SPA_AntiDosProperty", "UserAccessAvailProperty", "SvrHidenProperty", "FwRuleConsistentProperty", "FwCorrectProperty"], check_deadlock=False,
      replace={"SDPSvrCfg": "const_1645172937699121000", "NAT_FLAG": "const_1645172937699122000", "USER_BASEPORT": "const_1645172937699123000", "MATCH_ANY": "const_1645172937699124000", "UNKNOWN_AUTH_ID": "const_1645172937699125000", "AttackerCfg": "const_1645172937699126000", "ClientCfg": "const_1645172937699127000", "ATTACKER_BASEPORT": "const_1645172937699128000", "SvrCfg": "const_1645172937699129000"})
