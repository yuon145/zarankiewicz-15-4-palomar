module
public import Tops8
@[expose] public section


/-!
Separate a sorted list of rows at the two deficit thresholds. The weight
budget forces at least 17 − 2|P| rows of deficit four once the rows P
of deficit three have been chosen.
-/
namespace EightB

theorem split_at8 (n : Nat) (W : List Nat) (s : Sorted W) (bd : ∀ m ∈ W, n ≤ pc m) :
    ∃ A B : List Nat, W = A ++ B ∧ (∀ m ∈ A, pc m = n) ∧ (∀ m ∈ B, n+1 ≤ pc m) := by
  induction W with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x X ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp s
    by_cases e : pc x = n
    · obtain ⟨A,B,eq,a,b⟩ := ih rest (fun m hm => bd m (List.mem_cons_of_mem _ hm))
      refine ⟨x::A,B,by rw [eq,List.cons_append],?_,b⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|h
      · exact e
      · exact a m h
    · have gt : n+1 ≤ pc x := by
        have := bd x List.mem_cons_self
        omega
      refine ⟨[],x::X,rfl,by simp,?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|h
      · exact gt
      · exact Nat.le_trans gt (rowKey_mono (first m h))

theorem bound_cost8 {A : List Nat} {n : Nat} (h : ∀ m ∈ A, n ≤ pc m) :
    n * A.length ≤ cost A := by
  induction A with
  | nil => simp [cost]
  | cons m A ih =>
    have h1 := h m List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at h2 ⊢
    omega

theorem cost_append8 (A B : List Nat) : cost (A++B) = cost A + cost B := by
  simp [cost]

theorem split8 {W : List Nat} {k : Nat} (v : Valid W k) (s : Sorted W) (o : Optimal W) :
    ∃ P X Z : List Nat, W = P++X++Z ∧ P ∈ tops ∧ (∀ m ∈ P, pc m = 3) ∧
      (∀ m ∈ X, pc m = 4) ∧ (∀ m ∈ Z, 5 ≤ pc m) ∧
      4 ≤ P.length ∧ 17 - 2*P.length ≤ X.length := by
  obtain ⟨P,B,rfl,p,b⟩ := split_at8 3 W s (fun m hm => (v.wt m hm).1)
  have l : 4 ≤ P.length := by
    have hh := v.four
    have z : B.filter (fun m => pc m == 3) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm bad
      have := b m hm
      have eq := beq_iff_eq.mp bad
      omega
    rw [List.filter_append,z,List.append_nil] at hh
    exact Nat.le_trans hh (List.length_filter_le _ _)
  have mem := tops_classified v o p l
  have sb : Sorted B := List.Pairwise.sublist (List.sublist_append_right P B) s
  obtain ⟨X,Z,rfl,x,z⟩ := split_at8 4 B sb b
  refine ⟨P,X,Z,(List.append_assoc P X Z).symm,mem,p,x,z,l,?_⟩
  have hp := bound_cost8 (n := 3) (A := P) (fun m hm => Nat.le_of_eq (p m hm).symm)
  have hx := bound_cost8 (n := 4) (A := X) (fun m hm => Nat.le_of_eq (x m hm).symm)
  have hz := bound_cost8 z
  have c := v.cap
  have t := v.sum
  have d := v.len
  rw [cost_append8,cost_append8] at t
  rw [List.length_append,List.length_append] at d
  omega

end EightB
#print axioms EightB.split8
