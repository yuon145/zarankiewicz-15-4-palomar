module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_3 : List Nat := [53]
theorem okZ3_3 : startZ3_3.all ensure3 = true := by decide +kernel

end Phase75
