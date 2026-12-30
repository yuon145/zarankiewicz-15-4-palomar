module
public import Lookup48_0
public import Suffix48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def heavy48_0 : List Nat := [23,27,29,30,39,43,45,46,53,54,57,58,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240]
theorem domain48_0 : Eligible48 [3,12,48] heavy48_0 := by
  unfold Eligible48
  decide +kernel
def ensure48_0 (m : Nat) :=
  examine24 find48_0 0 (1+3-Z15Review71.pc 8 m) (6-up24 m) [m]
    (heavy48_0.filter (ready24 (1+3-Z15Review71.pc 8 m) (6-up24 m) (Phase72.rowKey m)))
end Review75
