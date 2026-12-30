module
public import Suffix24
public import Buckets24_0
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def heavy0 : List Nat := [30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,195,197,198,201,202,204,209,210,212,225,226,228]
theorem domain0 : Eligible [3,5,24] heavy0 := by
  unfold Eligible
  decide +kernel
def ensure0 (m : Nat) :=
  examine24 bucket0 0 (1+3-Z15Review71.pc 8 m) (1-up24 m) [m]
    (heavy0.filter (ready24 (1+3-Z15Review71.pc 8 m) (1-up24 m) (Phase72.rowKey m)))

end Phase75
