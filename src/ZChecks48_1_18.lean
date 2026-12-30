module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_18 : List Nat := [86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142]
theorem passAt1_18 : checkAt1_18.all ensure48_1 = true := by decide +kernel
end Review75
