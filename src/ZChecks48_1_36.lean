module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_36 : List Nat := [147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,197,198]
theorem passAt1_36 : checkAt1_36.all ensure48_1 = true := by decide +kernel
end Review75
