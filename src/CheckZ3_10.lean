module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_10 : List Nat := [86,89,90]
theorem okZ3_10 : startZ3_10.all ensure3 = true := by decide +kernel

end Phase75
