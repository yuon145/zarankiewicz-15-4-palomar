module
public import MasksTail
@[expose] public section

namespace Digits
open MasksTail
theorem head0 (v : Bool) (x : Nat) : ((if v then 1 else 0) + 2*x).testBit 0 = v := by
  cases v <;> simp [Nat.testBit_zero] <;> omega
theorem tail0 (v : Bool) (x j : Nat) : ((if v then 1 else 0) + 2*x).testBit (j+1) = x.testBit j := by
  rw [Nat.testBit_succ,show ((if v then 1 else 0) + 2*x)/2 = x by split <;> omega]
theorem get_digit (L : List Bool) (j : Nat) (hj : j < L.length) : (addDigits L).testBit j = L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rw [addDigits,head0];rfl
    | succ k =>
      rw [addDigits,tail0]
      exact ih _ (Nat.lt_of_succ_lt_succ hj)
theorem bound (s : List Bool) : addDigits s < 2^s.length := by
  induction s with
  | nil => decide
  | cons x xs ih => rw [addDigits,List.length_cons,Nat.pow_succ]; split <;> omega
theorem and_digits {α : Type} (L : List α) (f g : α → Bool) :
    addDigits (L.map f) &&& addDigits (L.map g) = addDigits (L.map (fun t => f t && g t)) := by
  induction L with
  | nil => simp [addDigits]
  | cons x xs ih =>
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    simp only [List.map_cons,addDigits]
    cases j with
    | zero => rw [head0,head0,head0]
    | succ k => rw [tail0,tail0,tail0,← Nat.testBit_and,ih]

theorem pop_digits (s : List Bool) (hs : s.length ≤ 14) :
    ClearBits.pop (addDigits s) = (s.filter id).length := by
  have aux : ∀ n, s.length ≤ n →
      ((List.range n).filter (addDigits s).testBit).length = (s.filter id).length := by
    intro n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have eq : s = (List.range s.length).map (addDigits s).testBit := by
        apply List.ext_getElem
        · simp
        · intro i h hi
          simp only [List.getElem_map,List.getElem_range]
          exact (get_digit s i h).symm
      conv => rhs;rw [eq]
      simp [List.filter_map]
    | succ t ih =>
      rw [← Nat.add_assoc]
      have hn : s.length ≤ s.length + t := Nat.le_add_right _ _
      have bd := bound s
      have up : addDigits s < 2^(s.length+t) := Nat.lt_of_lt_of_le bd (Nat.pow_le_pow_right (by decide) hn)
      simp [List.range_succ,Nat.testBit_lt_two_pow up,ih]
  exact aux 14 hs
end Digits
