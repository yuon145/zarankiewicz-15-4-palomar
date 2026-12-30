module
public import Basic8
@[expose] public section


namespace EightB
open EncodeTail Digits MasksTail

theorem lowColsDirect {W : List Nat} {k : Nat} (v : Valid W k) (j : Nat) (hj : j < 10) :
    (lows W).testBit j = decide (holes W j = 6) := by
  unfold lows low columns
  rw [get_digit _ j (by simpa),List.getElem_map,List.getElem_map,List.getElem_range]
  rw [pop_map _ _ (by simp [v.len])]
  have c := EncodeTail.complement W (fun m => m.testBit j)
  rw [v.len] at c
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,holes]
  omega

end EightB
#print axioms EightB.lowColsDirect
