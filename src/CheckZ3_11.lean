module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_11 : List Nat := [92,99]
theorem okZ3_11 : startZ3_11.all ensure3 = true := by decide +kernel

end Phase75
