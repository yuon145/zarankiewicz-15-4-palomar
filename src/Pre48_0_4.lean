module
public import Words48
public import Repack48
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 140000000
noncomputable def pSet0_4 : Tagged := []
theorem pre0_4 : packY 3 4 Y0 = pSet0_4 := by
  apply beq_iff_eq.mp
  decide +kernel
end Review75
