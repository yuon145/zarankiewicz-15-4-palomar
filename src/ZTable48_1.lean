module
public import ZChecks48_1_00
public import ZChecks48_1_18
public import ZChecks48_1_36
public import ZChecks48_1_54
public import ZChecks48_1_72
public import ZChecks48_1_90
public import ZChecks48_1_108
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
theorem suffix_lookup1 :
    examine24 find48_1 2 2 6 [] heavy48_1 = true := by
  rw [examine24,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change heavy48_1.all ensure48_1 = true
    have e : heavy48_1 = checkAt1_0 ++ checkAt1_18 ++ checkAt1_36 ++ checkAt1_54 ++ checkAt1_72 ++ checkAt1_90 ++ checkAt1_108 := by rfl
    rw [e]
    simp only [List.all_append,passAt1_0,passAt1_18,passAt1_36,passAt1_54,passAt1_72,passAt1_90,passAt1_108,Bool.and_true]
end Review75
