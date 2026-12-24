"""The models of the Examples' .cfg files of the same names."""

model("AllocatorRefinement", module="AllocatorRefinement", specification="Allocator",
      properties=["SimpleAllocator"], constants={"Clients": {ModelValue("c1"), ModelValue("c2"), ModelValue("c3")}, "Resources": {ModelValue("r1"), ModelValue("r2")}})

model("AllocatorImplementation", module="AllocatorImplementation", specification="Specification",
      invariants=["TypeInvariant", "ResourceMutex", "Invariant"], properties=["SchedAllocator"],
      constants={"Clients": {ModelValue("c1"), ModelValue("c2"), ModelValue("c3")}, "Resources": {ModelValue("r1"), ModelValue("r2")}})
