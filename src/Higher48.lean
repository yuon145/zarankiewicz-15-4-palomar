module
public import Split
@[expose] public section

namespace Review75
open Z15 Deletion

/-- Delete excess ones and remember that the surviving support is a subset. -/
theorem trim_subset (k d : Nat) (M : Mat) (h : NoFour M) (hw : weight M = k+d) :
    ∃ N : Mat, NoFour N ∧ weight N = k ∧
      (∀ i j, N i j = true → M i j = true) := by
  induction d generalizing M with
  | zero => exact ⟨M,h,by omega,fun _ _ a => a⟩
  | succ d ih =>
    obtain ⟨i,j,hit⟩ := weight_positive (M := M) (by omega)
    have smaller := clear_weight hit
    obtain ⟨N,same,w,sub⟩ := ih (clear M i j) (clear_safe h i j) (by omega)
    exact ⟨N,same,w,fun x y a => clear_le (sub x y a)⟩

theorem extend_minNine
    (at146 : ∀ M : Mat, Core M → MinNine M)
    (M : Mat) (safe : NoFour M) (size : 146 ≤ weight M) : MinNine M := by
  obtain ⟨N,good,w,sub⟩ := trim_subset 146 (weight M - 146) M safe (by omega)
  obtain ⟨r,c⟩ := at146 N ⟨good,w⟩
  have mono (i j : I) : bit N i j ≤ bit M i j := by
    unfold bit
    by_cases q : N i j = true
    · simp [q,sub i j q]
    · simp [q]
  constructor
  · intro i
    exact Nat.le_trans (r i) (Z15.upper (fun j _ => mono i j))
  · intro j
    exact Nat.le_trans (c j) (Z15.upper (fun i _ => mono i j))

end Review75
#print axioms Review75.extend_minNine
