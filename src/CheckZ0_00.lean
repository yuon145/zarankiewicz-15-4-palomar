module
public import Domain24_0
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ0_0 : List Nat := [30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,195,197,198,201,202,204,209,210,212,225,226,228]
theorem okZ0_0 : startZ0_0.all ensure0 = true := by decide +kernel

end Phase75
