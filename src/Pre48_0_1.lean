module
public import Words48
public import Repack48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 140000000
noncomputable def pSet0_1 : Tagged := []
theorem pre0_1 : packY 3 1 Y0 = pSet0_1 := by
  apply beq_iff_eq.mp
  decide +kernel
end Review75
