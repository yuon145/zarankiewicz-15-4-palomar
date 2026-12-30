module
public import MaskEncoding
@[expose] public section


/-! Simultaneous row and column permutations and their action on the two
    ordered mask vectors. A permutation indexes the old matrix by the new
    labels. The row pivot is moved to label 0 by realize_orders. -/
namespace Phase72
open Z15 Deletion Z15Review71

def rename (M : Mat) (r c : I → I) : Mat := fun i j => M (r i) (c j)

theorem order_map {L : List I} (h : L.Perm allLines) :
    ∃ r : I → I, allLines.map r = L := by
  have len : L.length = 15 := h.length_eq.trans List.length_finRange
  refine ⟨fun i => L.get (Fin.cast len.symm i), ?_⟩
  unfold allLines at *
  apply List.ext_getElem
  · rw [List.length_map,h.length_eq]
  · intro i _ _

    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem perm_injective (r : I → I) (hr : (allLines.map r).Perm allLines)
    {x y : I} (e : r x = r y) : x = y := by
  have nd := hr.symm.nodup nodupAll
  unfold allLines at nd
  have ne : ∀ i j : I, i.val < j.val → r i ≠ r j := by
    intro i j lt
    have li : i.val < ((List.finRange 15).map r).length := by
      rw [List.length_map,List.length_finRange]
      exact i.isLt
    have lj : j.val < ((List.finRange 15).map r).length := by
      rw [List.length_map,List.length_finRange]
      exact j.isLt
    have d := List.pairwise_iff_getElem.mp nd _ _ li lj lt
    rw [List.getElem_map,List.getElem_map,List.getElem_finRange,List.getElem_finRange] at d
    exact d
  rcases Nat.lt_trichotomy x.val y.val with lt | eq | gt
  · exact False.elim (ne _ _ lt e)
  · exact Fin.ext eq
  · exact False.elim (ne _ _ gt e.symm)

theorem perm_surjective (r : I → I) (hr : (allLines.map r).Perm allLines) (y : I) :
    ∃ x, r x = y := by
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (hr.mem_iff.mpr (memAll y))
  exact ⟨x,hx⟩

theorem perm_inverse (r : I → I) (hr : (allLines.map r).Perm allLines) :
    ∃ s : I → I, (allLines.map s).Perm allLines ∧ ∀ i, r (s i) = i := by
  let s := fun y => Classical.choose (perm_surjective r hr y)
  have rs : ∀ y, r (s y) = y := fun y => Classical.choose_spec (perm_surjective r hr y)
  have sr : s ∘ r = id := funext fun x => perm_injective r hr (rs (r x))
  have back := (hr.map s).symm
  rw [List.map_map,sr,List.map_id] at back
  exact ⟨s,back,rs⟩

theorem perm_total {L K : List I} (p : L.Perm K) (f : I → Nat) :
    total L f = total K f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [tot_cons,ih]
  | swap => simp only [tot_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem rename_row (M : Mat) (r c : I → I)
    (hc : (allLines.map c).Perm allLines) (i : I) :
    row (rename M r c) allLines i = row M allLines (r i) := by
  have h := perm_total hc (bit M (r i))
  unfold total at h
  rw [List.map_map] at h
  exact h

theorem rename_col (M : Mat) (r c : I → I)
    (hr : (allLines.map r).Perm allLines) (j : I) :
    col (rename M r c) allLines j = col M allLines (c j) := by
  have h := perm_total hr (fun i => bit M i (c j))
  unfold total at h
  rw [List.map_map] at h
  exact h

theorem rename_weight (M : Mat) (r c : I → I)
    (hr : (allLines.map r).Perm allLines) (hc : (allLines.map c).Perm allLines) :
    weight (rename M r c) = weight M := by
  have e : row (rename M r c) allLines = row M allLines ∘ r :=
    funext (rename_row M r c hc)
  have h := perm_total hr (row M allLines)
  unfold total at h
  rw [List.map_map] at h
  unfold weight
  rw [e]
  exact h

theorem rename_noFour (M : Mat) (r c : I → I)
    (hr : (allLines.map r).Perm allLines) (hc : (allLines.map c).Perm allLines)
    (safe : NoFour M) : NoFour (rename M r c) := by
  apply (noFour_iff_rect _).mpr
  rintro ⟨R,C,nr,nc,lr,lc,hits⟩
  apply (noFour_iff_rect _).mp safe
  have nr' : (R.map r).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (perm_injective r hr e)) nr)
  have nc' : (C.map c).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (perm_injective c hc e)) nc)
  refine ⟨R.map r,C.map c,nr',nc',by rw [List.length_map,lr],by rw [List.length_map,lc],?_⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact hits x hx y hy

theorem rename_small (M : Mat) (r c : I → I)
    (hr : (allLines.map r).Perm allLines) (hc : (allLines.map c).Perm allLines)
    (sm : Small M) : Small (rename M r c) := by
  obtain ⟨⟨safe,count⟩,cols,rows,a,ha⟩ := sm
  obtain ⟨b,hb⟩ := perm_surjective r hr a
  refine ⟨⟨rename_noFour M r c hr hc safe,(rename_weight M r c hr hc).trans count⟩,?_,?_,b,?_⟩
  · intro j
    rw [rename_col M r c hr]
    exact cols (c j)
  · intro i
    rw [rename_row M r c hc]
    exact rows (r i)
  · rw [rename_row M r c hc,hb,ha]

theorem rename_small_iff (M : Mat) (r c : I → I)
    (hr : (allLines.map r).Perm allLines) (hc : (allLines.map c).Perm allLines) :
    Small (rename M r c) ↔ Small M := by
  refine ⟨?_,rename_small M r c hr hc⟩
  intro h
  obtain ⟨s,hs,rs⟩ := perm_inverse r hr
  obtain ⟨t,ht,ct⟩ := perm_inverse c hc
  have eq : rename (rename M r c) s t = M := by
    funext i j
    simp only [rename,rs,ct]
  exact eq ▸ rename_small _ s t hs ht h

end Phase72
