module
public import Relabel73
@[expose] public section


/-! An ordered table is a list of all leaves. Search keys and cut
    reasons are untrusted. A successful lookup certifies membership
    regardless of the split values. Equal row masks are not erased.
    All comparisons use the earlier word and column definitions. -/
namespace Phase75
open Phase72 Phase73 Review72 Z15Review71

inductive Table24 where
  | leaf (v : List Nat)
  | pair (split : Nat) (left right : Table24)

def Table24.flat : Table24 → List (List Nat) → List (List Nat)
  | .leaf x, xs => x :: xs
  | .pair _ a b, xs => a.flat (b.flat xs)

def Table24.entry : Table24 → Nat → List Nat
  | .leaf x, _ => x
  | .pair k a b, n => if n < k then a.entry n else b.entry n

theorem Table24.subset (t : Table24) (xs : List (List Nat)) (u : List Nat)
    (hu : u ∈ xs) : u ∈ t.flat xs := by
  induction t generalizing xs with
  | leaf x => exact List.mem_cons_of_mem _ hu
  | pair k a b ia ib => exact ia _ (ib _ hu)

theorem Table24.present (t : Table24) (xs : List (List Nat)) (n : Nat) :
    t.entry n ∈ t.flat xs := by
  induction t generalizing xs with
  | leaf x => exact List.mem_cons_self
  | pair k a b ia ib =>
    rw [entry,flat]
    split
    · exact ia _
    · exact a.subset _ _ (ib _)

inductive Reason24 where
 | keep (index : Nat)
 | triple (a b c : Nat)
 | improve (W J : List Nat)

def checkReason (t : Table24) (u : List Nat) : Reason24 → Bool
 | .keep n => u == t.entry n
 | .triple a b c => decide ([a,b,c].Sublist u ∧ pc 8 (a ||| b ||| c) < 5)
 | .improve W J => decide (W.Perm u ∧ J.Perm (List.range 8)) &&
       smaller ((W.map (remask J)).map rowKey) (u.map rowKey)

theorem checkReason_sound (t : Table24) (u : List Nat) (entry : Reason24)
    (ok : checkReason t u entry = true) (tr : Triple u) (opt : Optimal u) :
    u ∈ t.flat [] := by
  cases entry with
  | keep n =>
    have eq : u = t.entry n := beq_iff_eq.mp ok
    exact eq.symm ▸ t.present [] n
  | triple a b c =>
    simp only [checkReason,decide_eq_true_eq] at ok
    exact False.elim (Nat.not_lt.mpr (tr a b c ok.1) ok.2)
  | improve W J =>
    simp only [checkReason,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact False.elim (optimal_relabel _ _ _ opt ok.1.1 ok.1.2 ok.2)

def screenAt (t : Table24) : List (List Nat) → List Reason24 → Bool
 | [], [] => true
 | u::us, c::cs => checkReason t u c && screenAt t us cs
 | _, _ => false

theorem screenAt_sound (t : Table24) (L : List (List Nat)) (K : List Reason24)
    (ok : screenAt t L K = true) (U : List Nat) (hu : U ∈ L)
    (tr : Triple U) (opt : Optimal U) : U ∈ t.flat [] := by
  induction L generalizing K with
  | nil => cases hu
  | cons a L ih =>
    cases K with
    | nil => simp [screenAt] at ok
    | cons c K =>
      rw [screenAt,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hu with rfl|m
      · exact checkReason_sound t _ _ ok.1 tr opt
      · exact ih _ ok.2 m

structure ScreenGroup24 (t : Table24) where
  inputs : List (List Nat)
  reasons : List Reason24
  valid : screenAt t inputs reasons = true

theorem screened24 (t : Table24) (groups : List (ScreenGroup24 t)) (U : List Nat)
    (hu : U ∈ (groups.map ScreenGroup24.inputs).flatten)
    (tr : Triple U) (opt : Optimal U) : U ∈ t.flat [] := by
  obtain ⟨L,hm,h⟩ := List.mem_flatten.mp hu
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
  exact screenAt_sound _ _ _ b.valid U h tr opt

end Phase75
#print axioms Phase75.screened24
