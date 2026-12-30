module
public import Suffix24
public import Buckets24_3
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def heavy3 : List Nat := [30,46,51,53,54,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,198,201,202,204,209,210,212,225,226,228,31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,171,173,174,179,181,182,199,203,205,206,211,213,214,227,229,230,63,95,111,119,159,175,183,207,215,231]
theorem domain3 : Eligible [3,5,24,40,192] heavy3 := by
  unfold Eligible
  decide +kernel
def ensure3 (m : Nat) :=
  examine24 bucket3 2 (3+3-Z15Review71.pc 8 m) (1-up24 m) [m]
    (heavy3.filter (ready24 (3+3-Z15Review71.pc 8 m) (1-up24 m) (Phase72.rowKey m)))

end Phase75
