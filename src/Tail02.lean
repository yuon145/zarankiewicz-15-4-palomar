module
public import TailStep21
public import TailsList21
@[expose] public section

namespace Review74
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
theorem tailCheck2 : tailPart21 137 = tail2 := by decide +kernel
end Review74
#print axioms Review74.tailCheck2
