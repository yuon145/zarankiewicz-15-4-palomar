module
public import GraphCounts
@[expose] public section


/-! Distinctness is a consequence for complete paths of this branch.
It is never used as a hypothesis to justify the original search. -/
namespace Scope73
open Phase72 Phase73 Z15Review71

private theorem must_avoid : ∀ a : Fin 256, pc 8 a.val = 3 →
    5 ≤ pc 8 (3 ||| a.val ||| a.val) → 5 ≤ pc 8 (5 ||| a.val ||| a.val) →
    (a.val &&& 7) = 0 := by decide +kernel

theorem whole_nodup (T : List Nat) (bd : ∀ m ∈ T, m < 256)
    (wt : ∀ m ∈ T, pc 8 m = 3) (tr : Triple (3::5::T))
    (one : (T.filter (fun m => (m &&& 7) == 0)).length ≤ 1) :
    (3::5::T).Nodup := by
  have nodup : T.Nodup := by
    apply List.pairwise_of_forall_sublist
    intro a b h e
    subst b
    have mem : a ∈ T := h.subset List.mem_cons_self
    have low := must_avoid ⟨a,bd a mem⟩ (wt a mem)
      (tr 3 a a ((h.cons 5).cons_cons 3)) (tr 5 a a ((h.cons_cons 5).cons 3))
    have twice := List.Sublist.length_le (h.filter (fun m => (m &&& 7) == 0))
    change (a &&& 7) = 0 at low
    have len := Nat.le_trans twice one
    simp [low] at len
  have a3 : 3 ∉ T := fun h => (by decide : pc 8 3 ≠ 3) (wt 3 h)
  have a5 : 5 ∉ T := fun h => (by decide : pc 8 5 ≠ 3) (wt 5 h)
  exact List.nodup_cons.mpr ⟨by simp [a3],List.nodup_cons.mpr ⟨a5,nodup⟩⟩

theorem path_nodup (tail : List Nat)
    (h : go (fun L => decide (L = 3::5::25::tail)) 14 [] rowPool 40 = true) :
    (3::5::25::tail).Nodup := by
  have g := Review73.graph_counts tail h
  exact whole_nodup _ g.bd g.wt g.tr (Nat.le_of_eq g.special)

end Scope73
#print axioms Scope73.whole_nodup
#print axioms Scope73.path_nodup
