module
public import NineCorner
public import NineTree
@[expose] public section

namespace Nine
open Z15 Deletion
/-- Each leaf certificate is checked against its exact internal rows. -/
def TailComplete : Prop := ∀ i : Nat, i < 1573 → ∃ p, proveBlock (terminal i) p = true
def AllInside : Prop :=
  ∀ D : List Nat, Valid D → Optimal D → Sorted D → Listed D

theorem neighbor_rule (cover : AllInside) (tail : TailComplete)
    {M : Mat} (h : Regular M 11 11) : Rule M := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,block⟩ := block_of_fail h bad
  obtain ⟨R,C,pr,pq,v,o,s⟩ := choose_valid M a block
  obtain ⟨i,lt,e⟩ := cover _ v o s
  obtain ⟨p,ok⟩ := tail i lt
  rw [← e] at ok
  obtain ⟨hi,deny⟩ := block_no ok (cost_identity block R C pr pq)
  obtain ⟨X,b,d,g⟩ := outer_exact h block R C pr pq hi
  exact deny X b d g

theorem close (cover : AllInside) (tail : TailComplete) :
    ¬ ∃ M, Regular M 11 11 :=
  exclude_eleven_of_rule (fun _ => neighbor_rule cover tail)
end Nine
#print axioms Nine.close
