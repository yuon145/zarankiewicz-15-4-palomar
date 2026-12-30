module
public import ZDomain48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
def checkAt1_90 : List Nat := [167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217]
theorem passAt1_90 : checkAt1_90.all ensure48_1 = true := by decide +kernel
end Review75
