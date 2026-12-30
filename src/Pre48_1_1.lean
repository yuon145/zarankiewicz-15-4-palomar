module
public import Words48
public import Repack48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 140000000
noncomputable def pSet1_1 : Tagged := []
theorem pre1_1 : packY 4 1 Y1 = pSet1_1 := by
  apply beq_iff_eq.mp
  decide +kernel
end Review75
