module
public import Lists19
public import Relabel73
@[expose] public section


/-! Adapted from the supplied review/ShortCheck.lean for the new 87-word target.
    A certificate attached to an interior either contains a forbidden
triple of positions, exhibits a better relabeling, or shows membership
in the final list. The list of inputs is checked separately. -/
namespace Phase74
open Phase72 Phase73 Review72 Z15Review71

inductive ShortCert where
  | keep
  | triple (a b c : Nat)
  | improve (W J : List Nat)

def checkShort (U : List Nat) : ShortCert → Bool
  | .keep => decide (U ∈ listed19)
  | .triple a b c => decide ([a,b,c].Sublist U ∧ pc 8 (a ||| b ||| c) < 5)
  | .improve W J => decide (W.Perm U ∧ J.Perm (List.range 8)) &&
      smaller ((W.map (remask J)).map rowKey) (U.map rowKey)

theorem checkShort_sound (U : List Nat) (entry : ShortCert) (ok : checkShort U entry = true)
    (opt : Optimal U) (tr : Triple U) : U ∈ listed19 := by
  cases entry with
  | keep => exact of_decide_eq_true ok
  | triple a b c =>
    simp only [checkShort,decide_eq_true_eq] at ok
    exact False.elim (Nat.not_lt.mpr (tr a b c ok.1) ok.2)
  | improve W J =>
    simp only [checkShort,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact False.elim (optimal_relabel _ W J opt ok.1.1 ok.1.2 ok.2)

def shortBlock (L : List (List Nat × ShortCert)) :=
  L.all fun e => checkShort e.1 e.2

theorem shortBlock_sound (L : List (List Nat × ShortCert)) (h : shortBlock L = true)
    (U : List Nat) (hu : U ∈ L.map Prod.fst)
    (opt : Optimal U) (tr : Triple U) : U ∈ listed19 := by
  obtain ⟨⟨V,e⟩,he,rfl⟩ := List.mem_map.mp hu
  exact checkShort_sound V e (List.all_eq_true.mp h _ he) opt tr

end Phase74
