module
public import Relabel73
@[expose] public section


/-! Each entry keeps a word or rejects it by witnessing a bad triple
or a strict improvement under explicit row and column permutations.
The checked output sequence uses a supplied list of claimed survivors.
It must match all kept words, in order, including multiplicities. -/
namespace Review74
open Phase72 Phase73 Review72 Z15Review71

inductive Cut21 where
  | keep
  | triple (a b c : Nat)
  | improve (W J : List Nat)

def screen21 : List (List Nat) → List Cut21 → List (List Nat) → Bool
  | [], [], [] => true
  | u::us, .keep::cs, v::vs => (u == v) && screen21 us cs vs
  | u::us, .triple a b c::cs, vs =>
      decide ([a,b,c].Sublist u ∧ pc 8 (a ||| b ||| c) < 5) &&
        screen21 us cs vs
  | u::us, .improve W J::cs, vs =>
      (decide (W.Perm u ∧ J.Perm (List.range 8)) &&
        smaller ((W.map (remask J)).map rowKey) (u.map rowKey)) &&
        screen21 us cs vs
  | _, _, _ => false

theorem screen21_sound (L : List (List Nat)) (K : List Cut21) (V : List (List Nat))
    (check : screen21 L K V = true)
    (u : List Nat) (mem : u ∈ L) (tr : Triple u) (op : Optimal u) : u ∈ V := by
  induction L generalizing K V with
  | nil => cases mem
  | cons a L ih =>
    cases K with
    | nil => simp [screen21] at check
    | cons tag K =>
      cases tag with
      | keep =>
        cases V with
        | nil => simp [screen21] at check
        | cons v V =>
          simp only [screen21,Bool.and_eq_true,beq_iff_eq] at check
          rcases List.mem_cons.mp mem with rfl|m
          · exact List.mem_cons.mpr (.inl check.1)
          · exact List.mem_cons_of_mem _ (ih _ _ check.2 m)
      | triple x y z =>
        simp only [screen21,Bool.and_eq_true,decide_eq_true_eq] at check
        rcases List.mem_cons.mp mem with rfl|m
        · exact False.elim (Nat.not_lt.mpr (tr x y z check.1.1) check.1.2)
        · exact ih _ _ check.2 m
      | improve W J =>
        simp only [screen21,Bool.and_eq_true,decide_eq_true_eq] at check
        rcases List.mem_cons.mp mem with rfl|m
        · exact False.elim (optimal_relabel _ W J op check.1.1.1 check.1.1.2 check.1.2)
        · exact ih _ _ check.2 m

structure Bundle21 where
  inputs : List (List Nat)
  reasons : List Cut21
  outputs : List (List Nat)
  checked : screen21 inputs reasons outputs = true

end Review74
#print axioms Review74.screen21_sound
