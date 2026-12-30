module
public import GraphDefs8
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def b8_03_000 : Tree8 := .step [] [(175,7),(215,7),(311,7),(335,7),(183,7),(207,7),(303,7),(343,7)]

theorem valid_b8_03_000 : check8 12 [896,608,536,7] 3091901042852412440295178704884652329699169782941676200286571986665474287972532873754231089115885993984 9 b8_03_000 = true := by
  decide +kernel

theorem jobs_b8_03_000 : tasks8 12 b8_03_000 = [] := by
  decide +kernel

theorem ends_b8_03_000 : leaves8 12 [896,608,536,7] 9 b8_03_000 = [] := by
  decide +kernel

end EightB
