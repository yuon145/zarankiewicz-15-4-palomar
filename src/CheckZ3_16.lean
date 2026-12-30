module
public import Domain24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ3_16 : List Nat := [198,201,202,204,209,210,212,225,226,228,31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,171,173,174,179,181,182,199,203,205,206,211,213,214,227,229,230,63,95,111,119,159,175,183,207,215,231]
theorem okZ3_16 : startZ3_16.all ensure3 = true := by decide +kernel

end Phase75
