module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_1 : List Nat := [46]
theorem okZ3_1 : startZ3_1.all ensure3 = true := by decide +kernel

end Phase75
