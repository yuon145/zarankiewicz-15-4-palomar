module
public import TailSuffices
@[expose] public section


/-!
The masks in a list are indexed by position. Adjacent interchange
preserves the multiset of every pair, triple and quadruple intersection.
-/
namespace Nine
open MasksTail TailSuffices

theorem pair_perm {A B : List Nat} (p : A.Perm B) :
    (pairs A).Perm (pairs B) := by
  induction p with
  | nil => exact .refl _
  | cons x p ih =>
    rw [pairs,pairs]
    exact (p.map _).append ih
  | swap x y L =>
    simp only [pairs,List.map_cons,List.cons_append,Nat.and_comm y x,←List.append_assoc]
    exact .cons _ (List.perm_append_comm.append_right _)
  | trans _ _ ih jh => exact ih.trans jh

theorem change_order (x y : Nat) :
    (fun a => y &&& (x &&& a)) = (fun a => x &&& (y &&& a)) := by
  funext a
  rw [← Nat.and_assoc,Nat.and_comm y x,Nat.and_assoc]

theorem triple_perm {A B : List Nat} (p : A.Perm B) :
    (triples A).Perm (triples B) := by
  induction p with
  | nil => exact .refl _
  | cons x p ih =>
    rw [triples,triples]
    exact ((pair_perm p).map _).append ih
  | swap x y L =>
    simp only [triples,pairs,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
    rw [change_order x y]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih jh => exact ih.trans jh

theorem quad_perm {A B : List Nat} (p : A.Perm B) :
    (quads A).Perm (quads B) := by
  induction p with
  | nil => exact .refl _
  | cons x p ih =>
    rw [quads,quads]
    exact ((triple_perm p).map _).append ih
  | swap x y L =>
    simp only [quads,triples,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
    rw [change_order x y]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih jh => exact ih.trans jh

theorem good_perm {A B : List Nat} (p : A.Perm B) (h : Good A) : Good B :=
  fun t ht => h t ((quad_perm p).mem_iff.mpr ht)

theorem roll {x : Nat} {X C : List Nat} (h : Good (x :: (X ++ C))) : Good (X ++ (x::C)) :=
  good_perm List.perm_middle.symm h

theorem entry_hit (C : List Nat) (i : Nat) (ci : i < C.length) : C[i]! ∈ C := by
  induction C generalizing i with
  | nil => simp at ci
  | cons a C ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [List.getElem!_cons_succ]
      exact List.mem_cons_of_mem _ (ih _ (Nat.lt_of_succ_lt_succ ci))

theorem pair_hit (C : List Nat) (i j : Nat) (ij : i < j) (jc : j < C.length) :
    C[i]! &&& C[j]! ∈ pairs C := by
  induction C generalizing i j with
  | nil => simp at jc
  | cons a C ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem!_cons_succ,pairs]
      cases i with
      | zero =>
        rw [List.getElem!_cons_zero]
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨_,entry_hit C j (Nat.lt_of_succ_lt_succ jc),rfl⟩)
      | succ i =>
        rw [List.getElem!_cons_succ]
        exact List.mem_append_right _
          (ih _ _ (Nat.lt_of_succ_lt_succ ij) (Nat.lt_of_succ_lt_succ jc))

theorem triple_hit (C : List Nat) (i j k : Nat)
    (ij : i < j) (jk : j < k) (kc : k < C.length) :
    C[i]! &&& (C[j]! &&& C[k]!) ∈ triples C := by
  induction C generalizing i j k with
  | nil => simp at kc
  | cons a C ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem!_cons_succ,List.getElem!_cons_succ,triples]
        cases i with
        | zero =>
          rw [List.getElem!_cons_zero]
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨_,pair_hit C j k (Nat.lt_of_succ_lt_succ jk) (Nat.lt_of_succ_lt_succ kc),rfl⟩)
        | succ i =>
          rw [List.getElem!_cons_succ]
          exact List.mem_append_right _
            (ih _ _ _ (Nat.lt_of_succ_lt_succ ij) (Nat.lt_of_succ_lt_succ jk)
                (Nat.lt_of_succ_lt_succ kc))

theorem triple_prefix {t : Nat} {C : List Nat} (ht : t ∈ triples C) (X : List Nat) :
    t ∈ triples (X ++ C) := by
  induction X with
  | nil => exact ht
  | cons x X ih =>
    rw [List.cons_append,triples]
    exact List.mem_append_right _ ih

theorem hit {x : Nat} {X C : List Nat} (h : Good (x :: (X ++ C)))
    (i j k : Nat) (ij : i < j) (jk : j < k) (kc : k < C.length) :
    ok (x &&& (C[i]! &&& (C[j]! &&& C[k]!))) = true :=
  List.all_eq_true.mp (good_cons h).1 _ (triple_prefix (triple_hit C i j k ij jk kc) X)

end Nine
#print axioms Nine.roll
#print axioms Nine.hit
