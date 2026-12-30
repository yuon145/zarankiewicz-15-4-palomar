module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_108 : List Nat := [218,220,227,229,230,233,234,236,241,242,244,248]
theorem passAt1_108 : checkAt1_108.all ensure48_1 = true := by decide +kernel
end Review75
