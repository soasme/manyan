"""The models of the Examples' .cfg files of the same names."""

model("VoucherIssue", module="VoucherIssue", specification="VTPSpec", invariants=["VTPTypeOK", "VTPConsistent"], properties=["VSpec"],
      check_deadlock=False,
      constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "H": {ModelValue("holder1"), ModelValue("holder2"), ModelValue("holder3")},
                 "I": {ModelValue("issuer1"), ModelValue("issuer2"), ModelValue("issuer3")}})

model("VoucherRedeem", module="VoucherRedeem", specification="VTPSpec", invariants=["VTPTypeOK", "VTPConsistent"],
      check_deadlock=False,
      constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "H": {ModelValue("holder1"), ModelValue("holder2"), ModelValue("holder3")},
                 "C": {ModelValue("collector1"), ModelValue("collector2"), ModelValue("collector3")}})

model("VoucherCancel", module="VoucherCancel", specification="VTPSpec", invariants=["VTPTypeOK", "VTPConsistent"],
      check_deadlock=False,
      constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "H": {ModelValue("holder1"), ModelValue("holder2"), ModelValue("holder3")},
                 "I": {ModelValue("issuer1"), ModelValue("issuer2"), ModelValue("issuer3")}})

model("VoucherTransfer", module="VoucherTransfer", specification="VTPSpec", invariants=["VTPTypeOK", "VTPConsistent"],
      check_deadlock=False,
      constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "SH": {ModelValue("src1"), ModelValue("src2"), ModelValue("src3")},
                 "DH": {ModelValue("dst1"), ModelValue("dst2"), ModelValue("dst3")}})

model("VoucherLifeCycle", module="VoucherLifeCycle", specification="VSpec", invariants=["VTypeOK", "VConsistent"],
      check_deadlock=False, constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")}})
