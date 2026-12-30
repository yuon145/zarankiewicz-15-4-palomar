module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_14 : List Nat := [141,142,147]
theorem okZ3_14 : startZ3_14.all ensure3 = true := by decide +kernel

end Phase75
