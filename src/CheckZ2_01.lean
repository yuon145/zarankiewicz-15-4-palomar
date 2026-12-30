module
public import Domain24_2
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def startZ2_1 : List Nat := [116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,195,197,198,201,202,204,209,210,212,225,226,228,31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,171,173,174,179,181,182,199,203,205,206,211,213,214,227,229,230]
theorem okZ2_1 : startZ2_1.all ensure2 = true := by decide +kernel

end Phase75
