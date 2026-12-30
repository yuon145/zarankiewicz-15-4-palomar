module
public import Basic8
@[expose] public section


namespace EightB
open Z15 EncodeTail Digits MasksTail

theorem remask_id (m : Nat) (hm : m < 1024) :
    remask (List.range 10) m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold remask
  by_cases hi : i < 10
  · rw [get_digit _ _ (by simpa),List.getElem_map,List.getElem_range]
  · have hl : 2^10 ≤ (2^i : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Digits.bound ((List.range 10).map m.testBit)
    rw [List.length_map,List.length_range] at hh
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh hl)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hl)).symm

theorem pc_remask (Q : List Nat) (m : Nat) (hq : Q.Perm (List.range 10)) (hm : m < 1024) :
    pc (remask Q m) = pc m := by
  suffices pc (remask Q m) = pc (remask (List.range 10) m) by
    exact this.trans (congrArg pc (remask_id m hm))
  have len : Q.length = 10 := hq.length_eq.trans (List.length_range)
  rw [pc,remask,pc,remask,pop_map _ _ (by omega),pop_map _ _ (by simp)]
  exact (hq.filter _).length_eq

theorem remask_encode (M : Mat) (R C : List I) (Q : List Nat)
    (lc : C.length = 10) (hq : Q.Perm (List.range 10)) :
    ∃ D, D.Perm C ∧ encode M R D = (encode M R C).map (remask Q) := by
  let atC := fun i : Nat => C[i]?.getD (0:I)
  have pos (i : Nat) (hi : i < C.length) : atC i = C[i] := by
    simp [atC,List.getElem?_eq_getElem hi]
  have orig : (List.range 10).map atC = C := by
    apply List.ext_getElem
    · simp [lc]
    · intro i hi h
      rw [List.getElem_map,List.getElem_range,pos i h]
  refine ⟨Q.map atC,orig ▸ hq.map atC,?_⟩
  rw [encode, encode, List.map_map]
  apply List.map_congr_left
  intro x _
  change addDigits ((Q.map atC).map fun j => !(M x j)) = remask Q _
  rw [List.map_map,remask]
  apply congrArg addDigits
  apply List.map_congr_left
  intro j hj
  have lt : j < C.length := by rw [lc];exact List.mem_range.mp (hq.mem_iff.mp hj)
  change (!(M x (atC j))) = (addDigits (C.map fun j => !(M x j))).testBit j
  rw [pos j lt,get_digit _ j (by simpa),List.getElem_map]

end EightB
#print axioms EightB.remask_encode
#print axioms EightB.pc_remask
