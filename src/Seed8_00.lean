module
public import RootDef8
@[expose] public section

namespace EightB
set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

def root8_0 : Nat := 3091764339682081672875210836503863077624268147859705717687668163009545298037984907284301411792585752576
theorem start8_0 : start8 [896,608,536,518] root8_0 := by
  unfold start8
  decide +kernel

end EightB
#print axioms EightB.start8_0
