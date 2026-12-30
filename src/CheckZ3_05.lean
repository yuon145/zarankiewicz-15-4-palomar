module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_5 : List Nat := [75]
theorem okZ3_5 : startZ3_5.all ensure3 = true := by decide +kernel

end Phase75
