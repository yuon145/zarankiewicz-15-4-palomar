module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_72 : List Nat := [91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158]
theorem passAt1_72 : checkAt1_72.all ensure48_1 = true := by decide +kernel
end Review75
