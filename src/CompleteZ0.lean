module
public import CheckZ0_00
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem completeZ0 :
    examine24 bucket0 1 1 1 [] heavy0 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy0.all ensure0 = true
    have e : heavy0 = startZ0_0 := by rfl
    rw [e]
    exact okZ0_0

end Phase75
