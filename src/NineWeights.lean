module
public import NineBase
@[expose] public section


/-!
Partition the four exterior column degrees of a distinguished eleven-row.
All rearrangements are represented by genuine list permutations, so
multiplicities are retained.
-/
namespace Nine
open Z15 Deletion

def Demand (T : Nat) (W : List Nat) : Prop :=
  (T = 94 ∧ (W.Perm [11,11,10,9] ∨ W.Perm [11,10,10,10])) ∨
  (T = 95 ∧ (W.Perm [11,11,9,9] ∨ W.Perm [11,10,10,9] ∨ W.Perm [10,10,10,10]))

theorem permNat_sum {X Y : List Nat} (p : X.Perm Y) : X.sum = Y.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y r => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem demand (T : Nat) (W : List Nat) (len : W.length = 4)
    (bounds : ∀ d ∈ W, 9 ≤ d ∧ d ≤ 11) (s : T + W.sum = 135)
    (lo : 94 ≤ T) (hi : T ≤ 95) : Demand T W := by
  let geq := fun a b : Nat => decide (a ≥ b)
  have p := List.mergeSort_perm W geq
  have ord := List.pairwise_mergeSort (le := geq)
    (by intro a b c; simp only [geq, decide_eq_true_eq]; omega)
    (by intro a b; simp only [geq,Bool.or_eq_true,decide_eq_true_eq]; omega) W
  obtain ⟨a,b,c,d,eq⟩ := fourItems (p.length_eq.trans len)
  rw [eq] at p ord
  have a11 := (bounds a (p.mem_iff.mp (by simp))).2
  have d9 := (bounds d (p.mem_iff.mp (by simp))).1
  rw [← permNat_sum p] at s
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
  simp [geq,List.pairwise_cons] at ord
  have cases5 :
      (T=94 ∧ a=11 ∧ b=11 ∧ c=10 ∧ d=9) ∨
      (T=94 ∧ a=11 ∧ b=10 ∧ c=10 ∧ d=10) ∨
      (T=95 ∧ a=11 ∧ b=11 ∧ c=9 ∧ d=9) ∨
      (T=95 ∧ a=11 ∧ b=10 ∧ c=10 ∧ d=9) ∨
      (T=95 ∧ a=10 ∧ b=10 ∧ c=10 ∧ d=10) := by
    by_cases t : T=94
    · by_cases bb : b=11
      · left; omega
      · right; left; omega
    · right; right
      by_cases bb : b=11
      · left; omega
      · right
        by_cases aa : a=11
        · left; omega
        · right; omega
  rcases cases5 with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,.inl p.symm⟩
  · exact .inl ⟨rfl,.inr p.symm⟩
  · exact .inr ⟨rfl,.inl p.symm⟩
  · exact .inr ⟨rfl,.inr (.inl p.symm)⟩
  · exact .inr ⟨rfl,.inr (.inr p.symm)⟩

end Nine
#print axioms Nine.demand
