module
public import HValid
@[expose] public section


/-!
Transfer from an indexed residual rectangle to the relaxed zero-mask
search. Distinctness of row *positions* in pair and triple tests comes
from R.Nodup, including when multiple row masks coincide. The width-free
Boolean digit identity is reused from the previous projection.
-/
namespace High
open Z15 Deletion EncodeTail MasksTail Digits

def miss (M : Mat) (C : List I) (i : I) := addDigits (C.map fun j => !(M i j))

theorem pop_zeros14 (M : Mat) (C : List I) (lc : C.length = 14) (i : I) :
    pc (miss M C i) + row M C i = 14 := by
  rw [pc,miss,pop_map _ _ (by omega),count_bit,complement,lc]

theorem pair_count (M : Mat) (x y : I) (C : List I) (lc : C.length = 14) :
    pc (miss M C x ||| miss M C y) + meet M C x y = 14 := by
  rw [pc,miss,miss,Nine.or_digits11,pop_map _ _ (by omega),← filter_row,count_bit,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j)) = (fun j => !(M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem triple_count (M : Mat) (x y z : I) (C : List I) (lc : C.length = 14) :
    pc (miss M C x ||| miss M C y ||| miss M C z) +
      meet M (C.filter (M x)) y z = 14 := by
  rw [pc,miss,miss,miss,Nine.or_digits11,Nine.or_digits11,pop_map _ _ (by omega),
    ← filter_row,count_bit,List.filter_filter,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j) || !(M z j)) =
      (fun j => !(M z j && M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> cases M z j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem transfer_pair {M : Mat} {R C : List I} (h : Block M R C) (x y : Nat)
    (sub : [x,y].Sublist (encode M R C)) : 8 ≤ pc (x ||| y) := by
  change [x,y].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain rfl := List.map_eq_nil_iff.mp eu
  have nd := hs.nodup h.nr
  have neq : i ≠ j := fun q => (List.nodup_cons.mp nd).1 (by simp [q])
  have b := h.pair i (hs.subset (by simp)) j (hs.subset (by simp)) neq
  have cnt := pair_count M i j C h.lc
  omega

theorem transfer_triple {M : Mat} {R C : List I} (h : Block M R C) (x y z : Nat)
    (sub : [x,y,z].Sublist (encode M R C)) : 11 ≤ pc (x ||| y ||| z) := by
  change [x,y,z].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain ⟨l,V,rfl,rfl,ev⟩ := List.map_eq_cons_iff.mp eu
  obtain rfl := List.map_eq_nil_iff.mp ev
  have nd := hs.nodup h.nr
  have ni := (List.nodup_cons.mp nd).1
  have nj := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have ij : i ≠ j := fun q => ni (by simp [q])
  have il : i ≠ l := fun q => ni (by simp [q])
  have jl : j ≠ l := fun q => nj (by simp [q])
  have b := h.triple i (hs.subset (by simp)) j (hs.subset (by simp))
    l (hs.subset (by simp)) ij il jl
  have cnt := triple_count M i j l C h.lc
  omega

theorem transfer_sum (M : Mat) (R C : List I) (lc : C.length = 14) :
    cost (encode M R C) + total R (row M C) = 14 * R.length := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    change pc (miss M C i) + cost (encode M R C) + total (i :: R) _ = _
    rw [tot_cons,List.length_cons]
    have e := pop_zeros14 M C lc i
    omega

theorem valid_of_block {M : Mat} {R C : List I} (h : Block M R C) :
    Valid (encode M R C) := by
  refine ⟨by rw [encode,List.length_map,h.lr],?_,?_,transfer_pair h,transfer_triple h,?_⟩
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have b := Digits.bound (C.map fun j => !(M i j))
    rw [List.length_map,h.lc] at b
    exact b
  · intro m hm
    change m ∈ R.map (miss M C) at hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have bounds := h.wt _ hi
    have weight := pop_zeros14 M C h.lc i
    omega
  · have e := transfer_sum M R C h.lc
    have floor := h.sum
    rw [h.lr] at e
    omega

end High
#print axioms High.valid_of_block
