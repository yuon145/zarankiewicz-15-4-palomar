module
public import Words48
public import Repack48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 140000000
noncomputable def pSet0_2 : Tagged := []
theorem pre0_2 : packY 3 2 Y0 = pSet0_2 := by
  apply beq_iff_eq.mp
  decide +kernel
end Review75
