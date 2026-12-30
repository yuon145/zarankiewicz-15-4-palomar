module
public import Domain24_2
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ2_0 : List Nat := [30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,102,105,106,108,113,114]
theorem okZ2_0 : startZ2_0.all ensure2 = true := by decide +kernel

end Phase75
