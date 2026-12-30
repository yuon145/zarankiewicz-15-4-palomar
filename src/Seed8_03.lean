module
public import RootDef8
@[expose] public section

namespace EightB
set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

def root8_3 : Nat := 3091901042852412440295178704884652329699169782941676200286571986665474287972532873754231089115885993984
theorem start8_3 : start8 [896,608,536,7] root8_3 := by
  unfold start8
  decide +kernel

end EightB
#print axioms EightB.start8_3
