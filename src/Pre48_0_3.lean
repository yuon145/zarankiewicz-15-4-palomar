module
public import Words48
public import Repack48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 140000000
noncomputable def pSet0_3 : Tagged := []
theorem pre0_3 : packY 3 3 Y0 = pSet0_3 := by
  apply beq_iff_eq.mp
  decide +kernel
end Review75
