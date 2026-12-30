module
public import Common
@[expose] public section


/- A numerical version, independent of the proposed 15 by 15 answer. -/
namespace Zarankiewicz15
open Deletion

def Attained (n w : Nat) : Prop :=
  ∃ M : Fin n → Fin n → Bool, ¬ HasRect M ∧ rawWeight M = w

noncomputable def weights (n : Nat) : List Nat := by
  classical
  exact (List.range (n*n+1)).filter (fun w => decide (Attained n w))

noncomputable def z44 (n : Nat) : Nat := (weights n).foldr max 0

theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (k : Nat) (b : ∀ i, f i ≤ k) :
    (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := b a
    omega

theorem count_limit {n : Nat} (M : Fin n → Fin n → Bool) : rawWeight M ≤ n*n := by
  unfold rawWeight
  have row (r : Fin n) :
      ((List.finRange n).map fun j => if M r j then 1 else 0).sum ≤ n := by
    simpa using sum_le (List.finRange n) (fun j => if M r j then 1 else 0) 1
      (by intro j; split <;> decide)
  simpa using sum_le (List.finRange n)
    (fun r => ((List.finRange n).map fun j => if M r j then 1 else 0).sum) n row

theorem member (n w : Nat) : w ∈ weights n ↔ Attained n w := by
  classical
  simp only [weights,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun p => ⟨by
    obtain ⟨M,_,rfl⟩ := p
    exact Nat.lt_succ_of_le (count_limit M),p⟩⟩

theorem max_spec (L : List Nat) (k : Nat) :
    L.foldr max 0 ≤ k ↔ ∀ w ∈ L, w ≤ k := by
  induction L with
  | nil => simp
  | cons x L ih => simp [Nat.max_le,ih]

theorem z44_le_iff (n k : Nat) : z44 n ≤ k ↔ Bound n k := by
  rw [z44,max_spec]
  constructor
  · intro h M safe
    exact h _ ((member n _).mpr ⟨M,safe,rfl⟩)
  · intro h w hw
    obtain ⟨M,safe,rfl⟩ := (member _ _).mp hw
    exact h M safe

theorem value_of_bounds {n t : Nat} (pos : Attained n t) (neg : Bound n t) :
    z44 n = t := by
  refine Nat.le_antisymm ((z44_le_iff n t).mpr neg) ?_
  obtain ⟨M,safe,rfl⟩ := pos
  exact (z44_le_iff n (z44 n)).mp (Nat.le_refl _) M safe

end Zarankiewicz15
#print axioms Zarankiewicz15.value_of_bounds
