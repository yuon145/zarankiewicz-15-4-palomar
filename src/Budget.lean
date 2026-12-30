module
public import PackSwap
@[expose] public section


/-! Arithmetic pruning for a sorted suffix. Equal masks may occur repeatedly.
A completion must obey these inequalities at every recursive step. -/
namespace Phase72
open Z15Review71

def RowSorted (L : List Nat) := L.Pairwise (fun a b => rowKey a ≤ rowKey b)
def ColSorted (L : List Nat) := L.Pairwise (fun a b => colKey a ≤ colKey b)
def cost (n : Nat) (L : List Nat) := (L.map (pc n)).sum

theorem rowSorted_tail {m : Nat} {T : List Nat} (h : RowSorted (m :: T)) : RowSorted T :=
  (List.pairwise_cons.mp h).2

theorem colSorted_tail {m : Nat} {T : List Nat} (h : ColSorted (m :: T)) : ColSorted T :=
  (List.pairwise_cons.mp h).2

theorem rowSorted_suffix {P T : List Nat} (h : RowSorted (P ++ T)) : RowSorted T :=
  (List.pairwise_append.mp h).2.1

theorem colSorted_suffix {P T : List Nat} (h : ColSorted (P ++ T)) : ColSorted T :=
  (List.pairwise_append.mp h).2.1

theorem cost_cons (n m : Nat) (T : List Nat) :
    cost n (m :: T) = pc n m + cost n T := by
  simp only [cost,List.map_cons,List.sum_cons]

theorem cost_append (n : Nat) (P T : List Nat) :
    cost n (P ++ T) = cost n P + cost n T := by
  simp only [cost,List.map_append,List.sum_append]

theorem row_mono {m n : Nat} (hm : m < 256) (hn : n < 256)
    (e : rowKey m ≤ rowKey n) : pc 8 m ≤ pc 8 n := by
  have := (rowKey_le hm hn).mp e
  omega

theorem col_anti {m n : Nat} (hm : m < 16384) (hn : n < 16384)
    (e : colKey m ≤ colKey n) : pc 14 n ≤ pc 14 m := by
  have := (colKey_le hm hn).mp e
  omega

/-- Any one entry may be singled out, with the other entries paying at
least the same baseline w. This does not rely on distinct mask values. -/
theorem cost_lower (n w : Nat) (L : List Nat) (h : ∀ u ∈ L, w ≤ pc n u) :
    L.length * w ≤ cost n L ∧
    ∀ u ∈ L, L.length * w + pc n u ≤ w + cost n L := by
  induction L with
  | nil => simp [cost]
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨lo,each⟩ := ih (fun u hu => h u (List.mem_cons_of_mem a hu))
    rw [List.length_cons,Nat.succ_mul,cost_cons]
    refine ⟨by omega,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · omega
    · have := each u ht
      omega

theorem cost_upper (n w : Nat) (L : List Nat) (h : ∀ u ∈ L, pc n u ≤ w) :
    cost n L ≤ L.length * w := by
  induction L with
  | nil => simp [cost]
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have := ih (fun u hu => h u (List.mem_cons_of_mem a hu))
    rw [List.length_cons,Nat.succ_mul,cost_cons]
    omega

theorem go_budget (m : Nat) (T : List Nat) (left : Nat)
    (s : RowSorted (m :: T)) (b : ∀ u ∈ m :: T, u < 256) (h : cost 8 (m :: T) ≤ left) :
    pc 8 m * (T.length + 1) ≤ left ∧ ∀ u ∈ T, pc 8 u ≤ left - T.length * pc 8 m := by
  have low : ∀ u ∈ T, pc 8 m ≤ pc 8 u := fun u hu =>
    row_mono (b m List.mem_cons_self) (b u (List.mem_cons_of_mem m hu))
      ((List.pairwise_cons.mp s).1 u hu)
  obtain ⟨lo,each⟩ := cost_lower 8 (pc 8 m) T low
  rw [cost_cons] at h
  rw [Nat.mul_comm (pc 8 m), Nat.succ_mul]
  refine ⟨by omega,?_⟩
  intro u hu
  have := each u hu
  omega

theorem extend_budget (m : Nat) (T : List Nat) (need : Nat)
    (s : ColSorted (m :: T)) (b : ∀ u ∈ m :: T, u < 16384) (h : need ≤ cost 14 (m :: T)) :
    need ≤ pc 14 m * (T.length + 1) := by
  have high : ∀ u ∈ T, pc 14 u ≤ pc 14 m := fun u hu =>
    col_anti (b m List.mem_cons_self) (b u (List.mem_cons_of_mem m hu))
      ((List.pairwise_cons.mp s).1 u hu)
  have := cost_upper 14 (pc 14 m) T high
  rw [cost_cons] at h
  rw [Nat.mul_comm, Nat.succ_mul]
  omega

end Phase72
