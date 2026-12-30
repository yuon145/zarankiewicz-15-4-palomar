module
public import TailStep21
public import TailsList21
@[expose] public section

namespace Review74
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
theorem tailCheck16 : tailPart21 200 = tail16 := by decide +kernel
end Review74
#print axioms Review74.tailCheck16
