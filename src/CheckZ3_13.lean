module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_13 : List Nat := [105,106,108,113,114,116,139]
theorem okZ3_13 : startZ3_13.all ensure3 = true := by decide +kernel

end Phase75
