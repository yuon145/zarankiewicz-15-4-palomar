module
public import CheckZ3_00
public import CheckZ3_01
public import CheckZ3_02
public import CheckZ3_03
public import CheckZ3_04
public import CheckZ3_05
public import CheckZ3_06
public import CheckZ3_07
public import CheckZ3_08
public import CheckZ3_09
public import CheckZ3_10
public import CheckZ3_11
public import CheckZ3_12
public import CheckZ3_13
public import CheckZ3_14
public import CheckZ3_15
public import CheckZ3_16
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem completeZ3 :
    examine24 bucket3 3 3 1 [] heavy3 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy3.all ensure3 = true
    have e : heavy3 = startZ3_0 ++ startZ3_1 ++ startZ3_2 ++ startZ3_3 ++ startZ3_4 ++ startZ3_5 ++ startZ3_6 ++ startZ3_7 ++ startZ3_8 ++ startZ3_9 ++ startZ3_10 ++ startZ3_11 ++ startZ3_12 ++ startZ3_13 ++ startZ3_14 ++ startZ3_15 ++ startZ3_16 := by rfl
    rw [e]
    simp only [List.all_append,okZ3_0,okZ3_1,okZ3_2,okZ3_3,okZ3_4,okZ3_5,okZ3_6,okZ3_7,okZ3_8,okZ3_9,okZ3_10,okZ3_11,okZ3_12,okZ3_13,okZ3_14,okZ3_15,okZ3_16,Bool.and_true]

end Phase75
