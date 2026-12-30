module
public import NineBlock
public import Digits
public import EncodeTail
@[expose] public section


/-!
New 11-column specialization of the deficit encoding from the submitted
Phase 8B Basic8 and Bridge8 sources. The sublist positions, not the
numerical values of the masks, determine the row indices.
-/
namespace Nine
open Z15 Deletion EncodeTail MasksTail Digits

def pc (m : Nat) := ClearBits.pop m
def cost (W : List Nat) := (W.map pc).sum
def holes (W : List Nat) (j : Nat) := (W.filter (fun m => m.testBit j)).length

structure Valid (W : List Nat) : Prop where
  len : W.length = 14
  bd : ∀ m ∈ W, m < 2048
  wt : ∀ m ∈ W, 2 ≤ pc m ∧ pc m ≤ 6
  pair : ∀ x y, [x,y].Sublist W → 5 ≤ pc (x ||| y)
  triple : ∀ x y z, [x,y,z].Sublist W → 8 ≤ pc (x ||| y ||| z)
  sum : cost W ≤ 60
  cols : ∀ j : Nat, j < 11 → 4 ≤ holes W j ∧ holes W j ≤ 6

theorem pop_zeros11 (M : Mat) (a : I) (C : List I) (pq : C.Perm (inside M a))
    (lc : C.length = 11) (i : I) :
    ClearBits.pop (addDigits (C.map fun j => !(M i j))) + row M (inside M a) i = 11 := by
  rw [pop_map _ _ (by omega),count_bit,← (pq.filter (M i)).length_eq,complement]
  exact lc

def miss (M : Mat) (C : List I) (i : I) := addDigits (C.map fun j => !(M i j))

theorem or_digits11 {α : Type} (L : List α) (f g : α → Bool) :
    addDigits (L.map f) ||| addDigits (L.map g) =
      addDigits (L.map (fun x => f x || g x)) := by
  induction L with
  | nil => simp [addDigits]
  | cons x L ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    simp only [List.map_cons,addDigits]
    cases i with
    | zero => rw [head0,head0,head0]
    | succ k => rw [tail0,tail0,tail0,← Nat.testBit_or,ih]

theorem pair_count (M : Mat) (a x y : I) (C : List I)
    (pq : C.Perm (inside M a)) (lc : C.length = 11) :
    pc (miss M C x ||| miss M C y) + meet M (inside M a) x y = 11 := by
  rw [pc,miss,miss,or_digits11,pop_map _ _ (by omega),← filter_row,count_bit,List.filter_filter]
  rw [← (pq.filter (fun j => M y j && M x j)).length_eq]
  have e : (fun j => !(M x j) || !(M y j)) = (fun j => !(M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem triple_count (M : Mat) (a x y z : I) (C : List I)
    (pq : C.Perm (inside M a)) (lc : C.length = 11) :
    pc (miss M C x ||| miss M C y ||| miss M C z) +
      meet M ((inside M a).filter (M x)) y z = 11 := by
  rw [pc,miss,miss,miss,or_digits11,or_digits11,pop_map _ _ (by omega),← filter_row,count_bit,
    List.filter_filter,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j) || !(M z j)) =
      (fun j => !(M z j && M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> cases M z j <;> rfl
  rw [← (pq.filter (fun j => M z j && M y j && M x j)).length_eq,e,EncodeTail.complement,lc]

theorem transfer_pair {M : Mat} {a : I} {R C : List I}
    (h : PivotBlock M a) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 11) (x y : Nat)
    (sub : [x,y].Sublist (encode M R C)) : 5 ≤ pc (x ||| y) := by
  change [x,y].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain rfl := List.map_eq_nil_iff.mp eu
  have nd := hs.nodup (pr.symm.nodup (nodupAll.erase a))
  have neq : i ≠ j := fun q => (List.nodup_cons.mp nd).1 (by simp [q])
  have b := h.pairs i (pr.mem_iff.mp (hs.subset (by simp))) j (pr.mem_iff.mp (hs.subset (by simp))) neq
  have cnt := pair_count M a i j C pq lc
  omega

theorem transfer_triple {M : Mat} {a : I} {R C : List I}
    (h : PivotBlock M a) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 11) (x y z : Nat)
    (sub : [x,y,z].Sublist (encode M R C)) : 8 ≤ pc (x ||| y ||| z) := by
  change [x,y,z].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain ⟨l,V,rfl,rfl,ev⟩ := List.map_eq_cons_iff.mp eu
  obtain rfl := List.map_eq_nil_iff.mp ev
  have nd := hs.nodup (pr.symm.nodup (nodupAll.erase a))
  have ni := (List.nodup_cons.mp nd).1
  have nj := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have ij : i ≠ j := fun q => ni (by simp [q])
  have il : i ≠ l := fun q => ni (by simp [q])
  have jl : j ≠ l := fun q => nj (by simp [q])
  have b := h.triples i (pr.mem_iff.mp (hs.subset (by simp))) j (pr.mem_iff.mp (hs.subset (by simp)))
    l (pr.mem_iff.mp (hs.subset (by simp))) ij il jl
  have cnt := triple_count M a i j l C pq lc
  omega

theorem holes_encode (M : Mat) (C S R : List I) (pr : R.Perm S)
    (j : Nat) (hj : j < C.length) :
    holes (encode M R C) j + col M S C[j] = S.length := by
  have hit : (fun m => Nat.testBit m j) ∘ miss M C = (fun i => !(M i C[j])) := by
    funext i
    rw [Function.comp_apply,miss,get_digit _ j (by simpa),List.getElem_map]
  change holes (R.map (miss M C)) j + total S (fun i => if M i C[j] then 1 else 0) = _
  rw [holes,List.filter_map,List.length_map,hit,(pr.filter _).length_eq,
    Deletion.filter_count,EncodeTail.complement]

theorem transfer_cols {M : Mat} {a : I} {R C : List I}
    (h : PivotBlock M a) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 11) (j : Nat) (hj : j < 11) :
    4 ≤ holes (encode M R C) j ∧ holes (encode M R C) j ≤ 6 := by
  have lt : j < C.length := by omega
  have b := h.cols C[j] (pq.mem_iff.mp (List.getElem_mem lt))
  have e := holes_encode M C _ R pr j lt
  rw [show (rest a).length = 14 from lenErase a] at e
  omega

theorem transfer_sum (M : Mat) (a : I) (R C : List I)
    (pq : C.Perm (inside M a)) (lc : C.length = 11) :
    cost (encode M R C) + total R (row M (inside M a)) = 11 * R.length := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    change pc (miss M C i) + cost (encode M R C) + total (i :: R) _ = _
    rw [tot_cons,List.length_cons]
    have e : pc (miss M C i) + row M (inside M a) i = 11 := pop_zeros11 M a C pq lc i
    omega


theorem cost_identity {M : Mat} {a : I} (h : PivotBlock M a) (R C : List I)
    (pr : R.Perm (rest a)) (pq : C.Perm (inside M a)) :
    cost (encode M R C) + total (rest a) (row M (inside M a)) = 154 := by
  have e := transfer_sum M a R C pq (pq.length_eq.trans h.lenI)
  have t : total R (row M (inside M a)) = total (rest a) (row M (inside M a)) :=
    (pr.map _).sum_nat
  rw [t, pr.length_eq, h.lenR] at e
  exact e

theorem valid_of_block {M : Mat} {a : I} (h : PivotBlock M a) (R C : List I)
    (pr : R.Perm (rest a)) (pq : C.Perm (inside M a)) : Valid (encode M R C) := by
  have lc := pq.length_eq.trans h.lenI
  have lr := pr.length_eq.trans h.lenR
  refine ⟨by rw [encode,List.length_map,lr],?_,?_,
    transfer_pair h pr pq lc, transfer_triple h pr pq lc, ?_, transfer_cols h pr pq lc⟩
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have b := Digits.bound (C.map fun j => !(M i j))
    rw [List.length_map,lc] at b
    exact b
  · intro m hm
    change m ∈ R.map (miss M C) at hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have bounds := h.rows _ (pr.mem_iff.mp hi)
    have weight : pc (miss M C i) + row M (inside M a) i = 11 :=
      pop_zeros11 M a C pq lc i
    omega
  · have e := cost_identity h R C pr pq
    have floor := h.heavy
    omega

end Nine
#print axioms Nine.cost_identity
#print axioms Nine.valid_of_block
