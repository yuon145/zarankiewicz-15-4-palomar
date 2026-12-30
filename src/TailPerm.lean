module
public import Canonical
@[expose] public section


/-! Reindex the eight inner columns by an explicit permutation, and
move one of the tail rows to third place.  A least word forbids this
if the first two masks are unchanged and the third key decreases. -/
namespace Review72
open Phase72 Z15 Deletion Z15Review71

private def imageCols (C : List I) (J : List Nat) : List I :=
  J.map (fun k => C[k]?.getD 0)

private def imageMask (m : Nat) : List Nat → Nat
  | [] => 0
  | k::J => 2 * imageMask m J + (if m.testBit k then 1 else 0)

private theorem image_order (C : List I) (len : C.length = 8)
    (J : List Nat) (hp : J.Perm (List.range 8)) :
    (imageCols C J).Perm C := by
  have h : imageCols C (List.range 8) = C := by
    unfold imageCols
    apply List.ext_getElem (by simp [len])
    intro k _ h
    simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem h,Option.getD_some]
  exact (hp.map (fun k => C[k]?.getD 0)).trans (h ▸ List.Perm.refl _)

private theorem image_mask (M : Mat) (C : List I) (x : I) (J : List Nat)
    (bound : ∀ i ∈ J, i < C.length) :
    innerMask M (imageCols C J) x = imageMask (innerMask M C x) J := by
  unfold innerMask imageCols
  induction J with
  | nil => rfl
  | cons k J ih =>
    have h := bound k List.mem_cons_self
    simp only [List.map_cons, pack, imageMask, read_bit,List.getElem?_eq_getElem h,
      Option.getD_some,Option.map_some,ih (fun i hi => bound i (List.mem_cons_of_mem k hi))]

private def improves (b c m : Nat) : Prop :=
  ∃ J : List Nat, J.Perm (List.range 8) ∧ imageMask 3 J = 3 ∧
    imageMask b J = b ∧ rowKey (imageMask m J) < rowKey c

private theorem tail_perm (M : Mat) (A B R C : List I)
    (hr : R.Perm A) (hc : C.Perm B) (len : C.length = 8)
    (best : LeastWord (Words M A B) (R.map (keyAt M C)))
    (b c : Nat) (U : List Nat)
    (eq : R.map (innerMask M C) = 3 :: b :: c :: U)
    (h : ∃ m ∈ U, improves b c m) : False := by
  obtain ⟨m,hm,J,hp,h3,hb,lt⟩ := h
  obtain ⟨x,R₁,rfl,hx,h₁⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨y,R₂,rfl,hy,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨z,T,rfl,hz,ht⟩ := List.map_eq_cons_iff.mp h₂
  rw [← ht] at hm
  obtain ⟨w,hw,hwm⟩ := List.mem_map.mp hm
  have hR : (x :: y :: w :: z :: T.erase w).Perm A := by
    have p : (w :: z :: T.erase w).Perm (z :: T) :=
      (List.Perm.swap z w _).trans ((List.perm_cons_erase hw).symm.cons z)
    exact ((p.cons y).cons x).trans hr
  have im (v : I) : innerMask M (imageCols C J) v = imageMask (innerMask M C v) J := by
    apply image_mask
    intro i hi
    rw [len]
    exact List.mem_range.mp (hp.mem_iff.mp hi)
  apply Nat.not_le.mpr lt
  apply best [rowKey 3,rowKey b] _ (T.map (keyAt M C)) _
    ((z :: T.erase w).map (keyAt M (imageCols C J)))
  · simp only [List.map_cons,List.cons_append,List.nil_append,keyAt,hx,hy,hz]
  · refine ⟨_,_,hR,(image_order C len J hp).trans hc,?_⟩
    simp only [List.map_cons,List.cons_append,List.nil_append,keyAt,im,hx,hy,hwm,h3,hb]

private theorem improves26 (m : Nat) (h : m ∈ [41, 49, 73, 81, 97, 137, 145, 161, 193]) : improves 5 26 m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0, 1, 2, 3, 5, 4, 6, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 4, 5, 3, 6, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 6, 4, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 4, 6, 3, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 5, 6, 3, 4, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 7, 4, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 4, 7, 3, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 5, 7, 3, 4, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 6, 7, 3, 4, 5], by decide +kernel⟩

theorem tail26_perm (M : Mat) (A B R C : List I)
    (hr : R.Perm A) (hc : C.Perm B) (len : C.length = 8)
    (best : LeastWord (Words M A B) (R.map (keyAt M C)))
    (U : List Nat) (eq : R.map (innerMask M C) = 3 :: 5 :: 26 :: U)
    (h : ∃ m ∈ U, m ∈ [41, 49, 73, 81, 97, 137, 145, 161, 193]) : False := by
  obtain ⟨m,hm,hs⟩ := h
  exact tail_perm M A B R C hr hc len best 5 26 U eq ⟨m,hm,improves26 m hs⟩

private theorem improves49 (m : Nat) (h : m ∈ [67, 69, 70, 73, 74, 76, 131, 133, 134, 137, 138, 140]) : improves 12 49 m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6], by decide +kernel⟩

theorem tail49_perm (M : Mat) (A B R C : List I)
    (hr : R.Perm A) (hc : C.Perm B) (len : C.length = 8)
    (best : LeastWord (Words M A B) (R.map (keyAt M C)))
    (U : List Nat) (eq : R.map (innerMask M C) = 3 :: 12 :: 49 :: U)
    (h : ∃ m ∈ U, m ∈ [67, 69, 70, 73, 74, 76, 131, 133, 134, 137, 138, 140]) : False := by
  obtain ⟨m,hm,hs⟩ := h
  exact tail_perm M A B R C hr hc len best 12 49 U eq ⟨m,hm,improves49 m hs⟩

end Review72
#print axioms Review72.tail26_perm
#print axioms Review72.tail49_perm
