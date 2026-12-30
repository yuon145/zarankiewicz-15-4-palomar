module
public import Remask8
public import LowMask8
@[expose] public section


/-!
Transport the matrix hypotheses to deficit masks indexed by arbitrary row
and column orders. Sublist witnesses refer to separate row positions even
when their numerical encodings coincide.
-/
namespace EightB
open Z15 Deletion TenPivot CloseTail EncodeTail MasksTail Digits

def miss (M : Mat) (C : List I) (i : I) := addDigits (C.map fun j => !(M i j))

theorem or_digits8 {α : Type} (L : List α) (f g : α → Bool) :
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
    (pq : C.Perm (inside M a)) (lc : C.length = 10) :
    pc (miss M C x ||| miss M C y) + meet M (inside M a) x y = 10 := by
  rw [pc,miss,miss,or_digits8,pop_map _ _ (by omega),← filter_row,count_bit,List.filter_filter]
  rw [← (pq.filter (fun j => M y j && M x j)).length_eq]
  have e : (fun j => !(M x j) || !(M y j)) = (fun j => !(M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem triple_count (M : Mat) (a x y z : I) (C : List I)
    (pq : C.Perm (inside M a)) (lc : C.length = 10) :
    pc (miss M C x ||| miss M C y ||| miss M C z) +
      meet M ((inside M a).filter (M x)) y z = 10 := by
  rw [pc,miss,miss,miss,or_digits8,or_digits8,pop_map _ _ (by omega),← filter_row,count_bit,
    List.filter_filter,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j) || !(M z j)) =
      (fun j => !(M z j && M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> cases M z j <;> rfl
  rw [← (pq.filter (fun j => M z j && M y j && M x j)).length_eq,e,EncodeTail.complement,lc]

theorem transfer_pair {M : Mat} {a : I} {R C : List I}
    (h : TenLocal.Local M (rest a) (inside M a)) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 10) (x y : Nat)
    (sub : [x,y].Sublist (encode M R C)) : 5 ≤ pc (x ||| y) := by
  change [x,y].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain rfl := List.map_eq_nil_iff.mp eu
  have nd := hs.nodup (pr.symm.nodup (nodupAll.erase a))
  have neq : i ≠ j := fun q => (List.nodup_cons.mp nd).1 (by simp [q])
  have b := h.2.2.1 i (pr.mem_iff.mp (hs.subset (by simp))) j (pr.mem_iff.mp (hs.subset (by simp))) neq
  have cnt := pair_count M a i j C pq lc
  omega

theorem transfer_triple {M : Mat} {a : I} {R C : List I}
    (h : TenLocal.Local M (rest a) (inside M a)) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 10) (x y z : Nat)
    (sub : [x,y,z].Sublist (encode M R C)) : 7 ≤ pc (x ||| y ||| z) := by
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
  have b := h.2.2.2 i (pr.mem_iff.mp (hs.subset (by simp))) j (pr.mem_iff.mp (hs.subset (by simp)))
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
    (h : TenLocal.Local M (rest a) (inside M a)) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 10) (j : Nat) (hj : j < 10) :
    5 ≤ holes (encode M R C) j ∧ holes (encode M R C) j ≤ 6 := by
  have lt : j < C.length := by omega
  have b := h.2.1 C[j] (pq.mem_iff.mp (List.getElem_mem lt))
  have e := holes_encode M C _ R pr j lt
  rw [show (rest a).length = 14 from lenErase a] at e
  omega

theorem transfer_low {M : Mat} {a : I} {k : Nat} (h : Inner M a k)
    (R C : List I) (pr : R.Perm (rest a))
    (pq : C.Perm (inside M a)) (lc : C.length = 10) (hk : k = 3) :
    lowCond (encode M R C) := by
  obtain ⟨l,u,cols⟩ := h.2.2.2.2.2.2.2 hk
  let P := fun j => col M (rest a) j == 8
  let Q := fun i => decide (row M (TenMark.L M a) i ≤ 1)
  have rowperm : (R.filter Q).Perm (TenMark.U M a) := pr.filter Q
  have colperm : (C.filter P).Perm (TenMark.L M a) := pq.filter P
  have rows_eq : lowRows (encode M R C) = encode M (R.filter Q) C := by
    unfold lowRows lows
    rw [low_eq M a R C pr lc,encode,List.filter_map,encode]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro i _
    simp only [Function.comp_def,pc,low_hits M a C pq lc i,Q]
  refine ⟨?_,?_,?_⟩
  · rw [pc,lows,low_eq M a R C pr lc,pop_map _ _ (by omega)]
    exact colperm.length_eq.trans l
  · rw [rows_eq,encode,List.length_map]
    exact rowperm.length_eq.trans u
  · intro j hj
    have lt : j < C.length := by omega
    have mem : C[j] ∈ inside M a := pq.mem_iff.mp (List.getElem_mem lt)
    have inside_eq : C[j] ∈ TenMark.L M a ↔ holes (encode M R C) j = 6 := by
      change C[j] ∈ (inside M a).filter P ↔ _
      rw [List.mem_filter, and_iff_right mem]
      unfold P
      rw [beq_iff_eq]
      have he := holes_encode M C _ R pr j lt
      rw [show (rest a).length = 14 from lenErase a] at he
      omega
    have tests := cols _ mem
    have e := holes_encode M C _ _ rowperm j lt
    rw [u] at e
    rw [rows_eq]
    constructor
    · intro q
      have := tests.1 (inside_eq.mpr q)
      omega
    · intro nq
      have := tests.2 (fun t => nq (inside_eq.mp t))
      omega

theorem transfer_sum (M : Mat) (a : I) (R C : List I)
    (pq : C.Perm (inside M a)) (lc : C.length = 10) :
    cost (encode M R C) + total R (row M (inside M a)) = 10 * R.length := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    change pc (miss M C i) + cost (encode M R C) + total (i :: R) _ = _
    rw [tot_cons,List.length_cons]
    have e : pc (miss M C i) + row M (inside M a) i = 10 := pop_zeros M a C pq lc i
    omega
theorem valid_of_inner {M : Mat} {a : I} {k : Nat} (h : Inner M a k) (R C : List I)
    (pr : R.Perm (rest a)) (pq : C.Perm (inside M a)) : Valid (encode M R C) k := by
  have lc := pq.length_eq.trans h.1
  have lr := pr.length_eq.trans h.2.1
  have loc := h.2.2.1
  have weight (i : I) : pc (miss M C i) + row M (inside M a) i = 10 :=
    pop_zeros M a C pq lc i
  refine ⟨by rw [encode,List.length_map,lr],?_,?_,?_,
    transfer_pair loc pr pq lc, transfer_triple loc pr pq lc, ?_, h.2.2.2.2.2.1,
    transfer_cols loc pr pq lc, transfer_low h R C pr pq lc⟩
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have b := Digits.bound (C.map fun j => !(M i j))
    rw [List.length_map,lc] at b
    exact b
  · intro m hm
    change m ∈ R.map (miss M C) at hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have lo := loc.1 _ (pr.mem_iff.mp hi)
    have up := h.2.2.2.1 _ (pr.mem_iff.mp hi)
    have := weight i
    omega
  · have f : (fun m => pc m == 3) ∘ miss M C = (fun i => row M (inside M a) i == 7) := by
      funext i
      rw [Function.comp_apply,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      have := weight i
      omega
    change 4 ≤ ((R.map (miss M C)).filter (fun m => pc m == 3)).length
    rw [List.filter_map,List.length_map,f,(pr.filter _).length_eq]
    exact h.2.2.2.2.1
  · have sm := h.2.2.2.2.2.2.1
    have e := transfer_sum M a R C pq lc
    have t : total R (row M (inside M a)) = total (rest a) (row M (inside M a)) :=
      (pr.map _).sum_nat
    omega
end EightB
#print axioms EightB.valid_of_inner
