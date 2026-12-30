module
public import CheckZ2_00
public import CheckZ2_01
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem completeZ2 :
    examine24 bucket2 2 2 1 [] heavy2 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy2.all ensure2 = true
    have e : heavy2 = startZ2_0 ++ startZ2_1 := by rfl
    rw [e]
    simp only [List.all_append,okZ2_0,okZ2_1,Bool.and_true]

end Phase75
