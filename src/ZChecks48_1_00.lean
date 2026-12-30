module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_0 : List Nat := [23,27,29,30,39,43,45,46,53,54,57,58,71,75,77,78,83,85]
theorem passAt1_0 : checkAt1_0.all ensure48_1 = true := by decide +kernel
end Review75
