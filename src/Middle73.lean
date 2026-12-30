module
public import Color73
public import Block73
@[expose] public section


/-! The next mask after [3,5,25,41] has weight three and is at least
41. Three of the four earlier rows, paired in turn with 41, rule out
all remaining values up to 56 except 50 and 52. -/
namespace Phase73
open Phase72 Z15Review71

theorem small_fifth : ∀ m : Fin 57, 41 ≤ m.val → pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 41 ||| m.val) → 5 ≤ pc 8 (5 ||| 41 ||| m.val) →
    5 ≤ pc 8 (25 ||| 41 ||| m.val) → m.val = 50 ∨ m.val = 52 := by decide +kernel

theorem middle (e : Nat) (U : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::e::U)) 14 [] rowPool 40 = true) :
    pc 8 e = 3 ∧ (e = 50 ∨ e = 52 ∨ ∀ m ∈ e::U, 56 < m) := by
  obtain ⟨len,sorted,bd,_,cap,tr⟩ := from_root _ h
  have size : (e::U).length = 10 := by simp only [List.length_cons] at len ⊢; omega
  have sub : (e::U).Sublist (3::5::25::41::e::U) :=
    List.sublist_append_right [3,5,25,41] (e::U)
  have small : ∀ m ∈ e::U, m < 256 := fun m hm => bd m (sub.subset hm)
  have tail := rowSorted_tail (rowSorted_tail (rowSorted_tail sorted))
  have lower : ∀ m ∈ e::U, 3 ≤ pc 8 m :=
    fun m hm => row_mono (by decide : 41 < 256) (small m hm) ((List.pairwise_cons.mp tail).1 m hm)
  rw [cost_cons,cost_cons,cost_cons,cost_cons, show pc 8 3 = 2 by decide,
      show pc 8 5 = 2 by decide, show pc 8 25 = 3 by decide, show pc 8 41 = 3 by decide] at cap
  have wt : ∀ m ∈ e::U, pc 8 m = 3 := by
    intro m hm
    have w := (cost_lower 8 3 (e::U) lower).2 m hm
    rw [size] at w
    have := lower m hm
    omega
  have we := wt e List.mem_cons_self
  refine ⟨we,?_⟩
  by_cases high : 56 < e
  · right; right
    intro m hm
    have le : rowKey e ≤ rowKey m := by
      rcases List.mem_cons.mp hm with rfl | hs
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp (rowSorted_tail tail)).1 m hs
    have c := (rowKey_le (small e List.mem_cons_self) (small m hm)).mp le
    rw [we,wt m hm] at c
    omega
  · have c := (rowKey_le (by decide : 41 < 256) (small e List.mem_cons_self)).mp
      ((List.pairwise_cons.mp tail).1 e List.mem_cons_self)
    rw [show pc 8 41 = 3 by decide,we] at c
    have q : [41,e].Sublist (41::e::U) :=
      (List.singleton_sublist.mpr List.mem_cons_self).cons_cons 41
    have a := tr 3 41 e (((q.cons 25).cons 5).cons_cons 3)
    have b := tr 5 41 e (((q.cons 25).cons_cons 5).cons 3)
    have d := tr 25 41 e (((q.cons_cons 25).cons 5).cons 3)
    rcases small_fifth ⟨e,by omega⟩ (by change 41 ≤ e;omega) we a b d with h50|h52
    · exact Or.inl h50
    · exact Or.inr (Or.inl h52)

end Phase73
