module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_15 : List Nat := [149,150,153,154,156,163,165,166,169,170,172,177,178,180]
theorem okZ3_15 : startZ3_15.all ensure3 = true := by decide +kernel

end Phase75
