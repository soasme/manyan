"""The models of the Examples' .cfg files of the same names."""

model("MC", module="MC", specification="FairSpec", invariants=["SPASafeLaw", "DataAccessSafeLaw"],
      properties=["SPA_AvailableProperty", "SPA_AntiDosProperty", "UserAccessAvailProperty", "SvrHidenProperty", "FwRuleConsistentProperty", "FwCorrectProperty"], check_deadlock=False,
      replace={"ClientCfg": "const_1673873984308273000", "SDPSvrCfg": "const_1673873984308274000", "SvrCfg": "const_1673873984308275000", "MATCH_ANY": "const_1673873984308276000", "USER_BASEPORT": "const_1673873984308277000", "ATTACKER_BASEPORT": "const_1673873984308278000", "AttackerCfg": "const_1673873984308279000", "NAT_FLAG": "const_1673873984308280000", "UNKNOWN_AUTH_ID": "const_1673873984308281000"})
