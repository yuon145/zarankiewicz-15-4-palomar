module
public import Pair5
public import Block73
@[expose] public section


/-! Reject a fifth row if a checked permutation of positions has the
same first four masks and a strictly smaller fifth key. No condition on
the remainder of the competing ordering is necessary. -/
namespace Phase73
open Review72 Phase72 Z15Review71

theorem improve_fifth (e : Nat) (U W V J D : List Nat)
    (opt : Optimal (3::5::25::41::e::U))
    (p : (W ++ V).Perm (3::5::25::41::e::U)) (j : J.Perm (List.range 8))
    (eq : W.map (remask J) = 3::5::25::41::50::D) (lt : rowKey 50 < rowKey e) : False := by
  apply optimal_relabel _ _ J opt p j
  rw [List.map_append,eq]
  simp only [List.cons_append,List.map_cons,smaller,decide_eq_true lt]
  simp

theorem swap52 (U : List Nat) (opt : Optimal (3::5::25::41::52::U)) : False := by
  obtain ⟨J,W,j,p,eq⟩ := cert52
  exact improve_fifth 52 U W U J [] opt (p.append_right U) j eq (by decide)

theorem swap5 (e a b : Nat) (U V : List Nat)
    (opt : Optimal (3::5::25::41::e::U)) (p : (a::b::V).Perm (e::U)) (pr : P5 a b)
    (he : pc 8 e = 3) (hi : 56 < e) : False := by
  obtain ⟨J,W,j,q,h⟩ := pr
  have eq := (List.take_append_drop 5 (W.map (remask J))).symm
  rw [h] at eq
  have rel : (W ++ V).Perm (3::5::25::41::e::U) :=
    (q.append_right V).trans ((((p.cons 41).cons 25).cons 5).cons 3)
  have lt : rowKey 50 < rowKey e := by
    unfold rowKey
    rw [he,show pc 8 50 = 3 by decide]
    omega
  exact improve_fifth e U W V J _ opt rel j eq lt

end Phase73
