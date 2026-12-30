module
public import CheckZ1_00
public import CheckZ1_01
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem completeZ1 :
    examine24 bucket1 2 2 1 [] heavy1 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy1.all ensure1 = true
    have e : heavy1 = startZ1_0 ++ startZ1_1 := by rfl
    rw [e]
    simp only [List.all_append,okZ1_0,okZ1_1,Bool.and_true]

end Phase75
