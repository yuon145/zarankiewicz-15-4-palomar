module
public import Domain24_1
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ1_0 : List Nat := [30,46,51,53,54,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141]
theorem okZ1_0 : startZ1_0.all ensure1 = true := by decide +kernel

end Phase75
