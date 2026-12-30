module
public import ZChecks48_0_00
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
theorem suffix_lookup0 :
    examine24 find48_0 1 1 6 [] heavy48_0 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy48_0.all ensure48_0 = true
    have e : heavy48_0 = checkAt0_0 := by rfl
    rw [e]
    exact passAt0_0
end Review75
