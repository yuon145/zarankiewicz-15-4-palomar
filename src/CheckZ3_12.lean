module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_12 : List Nat := [101,102]
theorem okZ3_12 : startZ3_12.all ensure3 = true := by decide +kernel

end Phase75
