module
public import Canonical
@[expose] public section


/-!
Prefix relabeling certificates. A candidate prefix competing with a global
least word may be relabeled without preserving the original suffix order.
The comparison only concerns the first entry where the prefix keys differ.
-/
namespace Review72
open Phase72 Z15 Deletion Z15Review71

def pick {α : Type} [Inhabited α] (L : List α) (s : List Nat) : List α :=
  s.map fun i => L[i]?.getD default

theorem pick_perm {α : Type} [Inhabited α] (L : List α) (s : List Nat)
    (hs : s.Perm (List.range L.length)) : (pick L s).Perm L := by
  have h : pick L (List.range L.length) = L := by
    apply List.ext_getElem (by simp [pick])
    intro i _ hi
    simp only [pick,List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi,
      Option.getD_some]
  have pp : (pick L s).Perm (pick L (List.range L.length)) := hs.map _
  rw [h] at pp
  exact pp

theorem pick_map {α β : Type} [Inhabited α] [Inhabited β] (L : List α) (s : List Nat)
    (hs : s.Perm (List.range L.length)) (f : α → β) :
    (pick L s).map f = pick (L.map f) s := by
  simp only [pick,List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp (hs.mem_iff.mp hi)
  simp only [Function.comp_apply,List.getElem?_map,List.getElem?_eq_getElem lt,
    Option.map_some,Option.getD_some]

def remask (s : List Nat) (m : Nat) : Nat :=
  s.foldr (fun j v => 2 * v + if m.testBit j then 1 else 0) 0

theorem pack_pick (p : I → Bool) (C : List I) (s : List Nat)
    (hs : ∀ i ∈ s, i < C.length) : pack p (pick C s) = remask s (pack p C) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have lt := hs i List.mem_cons_self
    have h := ih fun j hj => hs j (List.mem_cons_of_mem i hj)
    change 2 * pack p (pick C s) + (if p (C[i]?.getD default) then 1 else 0) =
      2 * remask s (pack p C) + (if (pack p C).testBit i then 1 else 0)
    rw [h,read_bit,List.getElem?_eq_getElem lt]
    rfl

theorem pick_row_keys (M : Mat) (X C : List I) (r c : List Nat)
    (hr : r.Perm (List.range X.length)) (hc : c.Perm (List.range C.length)) :
    (pick X r).map (keyAt M (pick C c)) =
      ((pick (X.map (innerMask M C)) r).map (remask c)).map rowKey := by
  rw [← pick_map X r hr, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  unfold keyAt innerMask
  simp only [Function.comp_apply]
  rw [pack_pick _ C c (fun i hi => List.mem_range.mp (hc.mem_iff.mp hi))]

def smaller : List Nat → List Nat → Bool
  | u::U, v::V => decide (u < v) || (decide (u = v) && smaller U V)
  | _, _ => false

theorem smaller_split (Y X : List Nat) (h : smaller Y X = true) :
    ∃ P x T y V, X = P ++ x::T ∧ Y = P ++ y::V ∧ y < x := by
  induction Y generalizing X with
  | nil => cases X <;> simp [smaller] at h
  | cons y Y ih =>
    cases X with
    | nil => simp [smaller] at h
    | cons x X =>
      simp only [smaller,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with lt|⟨rfl,h⟩
      · exact ⟨[],x,X,y,Y,rfl,rfl,lt⟩
      · obtain ⟨P,a,T,b,V,e,f,l⟩ := ih X h
        exact ⟨y::P,a,T,b,V,congrArg (List.cons y) e,congrArg (List.cons y) f,l⟩

theorem reject_prefix (M : Mat) (A B R C : List I) (hr : R.Perm A) (hc : C.Perm B)
    (best : LeastWord (Words M A B) (R.map (keyAt M C)))
    (p U : List Nat) (eq : R.map (innerMask M C) = p ++ U) (r c : List Nat)
    (pr : r.Perm (List.range p.length)) (pc' : c.Perm (List.range C.length))
    (less : smaller (((pick p r).map (remask c)).map rowKey) (p.map rowKey) = true) :
    False := by
  obtain ⟨X,T,rfl,hX,_⟩ := List.map_eq_append_iff.mp eq
  have pr' : r.Perm (List.range X.length) := by simpa only [← hX, List.length_map] using pr
  have orig : X.map (keyAt M C) = p.map rowKey := by rw [← hX,List.map_map]; rfl
  have alt := pick_row_keys M X C r c pr' pc'
  rw [hX] at alt
  obtain ⟨P,x,V,y,W,e,f,l⟩ := smaller_split _ _ less
  apply Nat.not_le_of_gt l
  apply best P x (V ++ T.map (keyAt M C)) y (W ++ T.map (keyAt M (pick C c)))
  · rw [List.map_append,orig,e,List.append_assoc,List.cons_append]
  · refine ⟨pick X r ++ T,pick C c,((pick_perm X r pr').append_right T).trans hr,
      (pick_perm C c pc').trans hc,?_⟩
    rw [List.map_append,alt,f,List.append_assoc,List.cons_append]

theorem perm_cut (M : Mat) (A B R C : List I) (hr : R.Perm A) (hc : C.Perm B)
    (len : C.length = 8) (best : LeastWord (Words M A B) (R.map (keyAt M C)))
    (p U : List Nat) (eq : R.map (innerMask M C) = p ++ U)
    (bad : p = [3,5,28] ∨ p = [3,12,17] ∨ p = [3,12,20] ∨ p = [3,12,28] ∨ p = [3,12,52]) :
    False := by
  rcases bad with rfl|rfl|rfl|rfl|rfl
  · apply reject_prefix M A B R C hr hc best _ U eq [1,0,2] [0,2,1,3,4,5,6,7]
    all_goals first | decide +kernel | rw [len]; decide +kernel
  · apply reject_prefix M A B R C hr hc best _ U eq [0,2,1] [0,1,4,2,3,5,6,7]
    all_goals first | decide +kernel | rw [len]; decide +kernel
  · apply reject_prefix M A B R C hr hc best _ U eq [1,2,0] [2,3,4,0,1,5,6,7]
    all_goals first | decide +kernel | rw [len]; decide +kernel
  · apply reject_prefix M A B R C hr hc best _ U eq [1,0,2] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [len]; decide +kernel
  · apply reject_prefix M A B R C hr hc best _ U eq [1,0,2] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [len]; decide +kernel

end Review72
