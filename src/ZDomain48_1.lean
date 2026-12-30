module
public import Lookup48_1
public import Suffix48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def heavy48_1 : List Nat := [23,27,29,30,39,43,45,46,53,54,57,58,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,197,198,201,202,209,210,212,216,225,226,228,232,31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248]
theorem domain48_1 : Eligible48 [3,12,48,192] heavy48_1 := by
  unfold Eligible48
  decide +kernel
def ensure48_1 (m : Nat) :=
  examine24 find48_1 1 (2+3-Z15Review71.pc 8 m) (6-up24 m) [m]
    (heavy48_1.filter (ready24 (2+3-Z15Review71.pc 8 m) (6-up24 m) (Phase72.rowKey m)))
end Review75
