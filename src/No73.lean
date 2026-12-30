module
public import Relabel73
public import Color73
@[expose] public section


/-! What if the sixth mask were 73? Five of the eight remaining rows
must meet bit 7. The other three occur in just two possible sorted
patterns, both improvable by a permutation of the first nine rows. -/
namespace Review73
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

def pool73 : List Nat := [82,84,98,100,112]

set_option maxHeartbeats 2000000 in
theorem allowed73 : ∀ m : Fin 256, 73 ≤ m.val → pc 8 m.val = 3 →
    m.val.testBit 7 = false →
    5 ≤ pc 8 (3 ||| 73 ||| m.val) → 5 ≤ pc 8 (5 ||| 73 ||| m.val) →
    5 ≤ pc 8 (25 ||| 73 ||| m.val) → 5 ≤ pc 8 (41 ||| 73 ||| m.val) →
    m.val ∈ pool73 := by decide +kernel

def pairOK73 (a b : Nat) : Prop :=
  5 ≤ pc 8 (3 ||| a ||| b) ∧ 5 ≤ pc 8 (5 ||| a ||| b) ∧
    5 ≤ pc 8 (50 ||| a ||| b)

instance (a b : Nat) : Decidable (pairOK73 a b) := by unfold pairOK73; infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
theorem triple73 : ∀ a ∈ pool73, ∀ b ∈ pool73, ∀ c ∈ pool73,
    rowKey a ≤ rowKey b → rowKey b ≤ rowKey c →
    pairOK73 a b → pairOK73 a c → pairOK73 b c → 5 ≤ pc 8 (a ||| b ||| c) →
    [a,b,c] = [82,84,100] ∨ [a,b,c] = [84,98,100] := by decide +kernel

private theorem improved73 (U K V W J D : List Nat)
    (opt : Optimal (3::5::25::41::50::73::U)) (h : (K ++ V).Perm U)
    (p : W.Perm ([3,5,25,41,50,73] ++ K)) (j : J.Perm (List.range 8))
    (e : W.map (remask J) = 3::5::25::41::50::52::D) : False := by
  have q := (p.append_right V).trans (by
    rw [List.append_assoc]
    exact h.append_left [3,5,25,41,50,73] :
      (([3,5,25,41,50,73] ++ K) ++ V).Perm (3::5::25::41::50::73::U))
  apply optimal_relabel _ _ J opt q j
  rw [List.map_append,e]
  simp only [List.cons_append,List.map_cons,smaller,
    decide_eq_true (by decide : rowKey 52 < rowKey 73)]
  simp

theorem reject73 (U K V : List Nat) (opt : Optimal (3::5::25::41::50::73::U))
    (h : (K ++ V).Perm U) (casesK : K = [82,84,100] ∨ K = [84,98,100]) : False := by
  rcases casesK with rfl|rfl
  · apply improved73 U _ V [3,5,25,73,82,84,41,50,100] [0,1,2,3,4,6,5,7]
      [73,82,100] opt h <;> decide +kernel
  · apply improved73 U _ V [3,5,41,73,98,100,25,50,84] [0,1,2,3,5,6,4,7]
      [73,82,100] opt h <;> decide +kernel

theorem no73_aux (U : List Nat) (opt : Optimal (3::5::25::41::50::73::U))
    (h : go (fun L => decide (L = 3::5::25::41::50::73::U)) 14 [] rowPool 40 = true)
    (weights : ∀ m ∈ U, pc 8 m = 3)
    (sat : countCol (3::5::25::41::50::73::U) 7 = 5) : False := by
  obtain ⟨len,s,bd,_,_,tr⟩ := from_root _ h
  have lenU : U.length = 8 := by simp only [List.length_cons] at len; omega
  let p := fun m : Nat => m.testBit 7
  have num : (U.filter p).length = 5 := by
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,sm_cons,sm_cons,sm_cons,← countCol_sum] at sat
    have t : DM.bit 3 7 = 0 ∧ DM.bit 5 7 = 0 ∧ DM.bit 25 7 = 0 ∧
        DM.bit 41 7 = 0 ∧ DM.bit 50 7 = 0 ∧ DM.bit 73 7 = 0 := by decide
    change countCol U 7 = 5
    omega
  let K := U.filter (fun m => !(p m))
  have perm : (K ++ U.filter p).Perm U :=
    List.perm_append_comm.trans (List.filter_append_perm p U)
  have size : K.length = 3 := by
    have e := perm.length_eq
    rw [List.length_append,num,lenU] at e
    omega
  have sub : K.Sublist U := List.filter_sublist
  have sort := rowSorted_tail (rowSorted_tail (rowSorted_tail (rowSorted_tail (rowSorted_tail s))))
  have fits : ∀ m ∈ K, m ∈ pool73 := by
    intro m hm
    have hu := sub.subset hm
    have bound := bd m (List.mem_append_right [3,5,25,41,50,73] hu)
    have small := (rowKey_le (by decide : 73 < 256) bound).mp
      ((List.pairwise_cons.mp sort).1 m hu)
    have w := weights m hu
    have st : 73 ≤ m := by rw [w,show pc 8 73 = 3 by decide] at small;omega
    have off : m.testBit 7 = false := by
      simpa only [p,Bool.not_eq_true'] using (List.mem_filter.mp hm).2
    have a := (List.singleton_sublist.mpr hu).cons_cons 73
    exact allowed73 ⟨m,bound⟩ st w off
      (tr 3 73 m (((((a.cons 50).cons 41).cons 25).cons 5).cons_cons 3))
      (tr 5 73 m (((((a.cons 50).cons 41).cons 25).cons_cons 5).cons 3))
      (tr 25 73 m (((((a.cons 50).cons 41).cons_cons 25).cons 5).cons 3))
      (tr 41 73 m (((((a.cons 50).cons_cons 41).cons 25).cons 5).cons 3))
  apply reject73 U K (U.filter p) opt perm
  have pair : ∀ a b : Nat, [a,b].Sublist K → pairOK73 a b := by
    intro a b ab
    have q := (ab.trans sub).cons 73
    exact ⟨tr 3 a b (((((q.cons 50).cons 41).cons 25).cons 5).cons_cons 3),
           tr 5 a b (((((q.cons 50).cons 41).cons 25).cons_cons 5).cons 3),
           tr 50 a b (((((q.cons_cons 50).cons 41).cons 25).cons 5).cons 3)⟩
  have sk : RowSorted K := List.Pairwise.sublist sub (rowSorted_tail sort)
  have shape : ∃ a b c, K = [a,b,c] := by
    generalize K = L at size ⊢
    match L with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at size
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,eq⟩ := shape
  rw [eq] at sub sk fits pair ⊢
  have abc := tr a b c (sub.trans (List.sublist_append_right [3,5,25,41,50,73] U))
  have ab : [a,b].Sublist [a,b,c] := (List.Sublist.slnil.cons c).cons_cons b |>.cons_cons a
  have ac : [a,c].Sublist [a,b,c] := ((List.Sublist.refl [c]).cons b).cons_cons a
  have bc : [b,c].Sublist [a,b,c] := (List.Sublist.refl _).cons a
  exact triple73 a (fits a (by simp)) b (fits b (by simp)) c (fits c (by simp))
    ((List.pairwise_cons.mp sk).1 b (by simp)) ((List.pairwise_cons.mp (rowSorted_tail sk)).1 c (by simp))
    (pair _ _ ab) (pair _ _ ac) (pair _ _ bc) abc
end Review73
#print axioms Review73.no73_aux
