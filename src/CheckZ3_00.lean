module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_0 : List Nat := [30]
theorem okZ3_0 : startZ3_0.all ensure3 = true := by decide +kernel

end Phase75
