module
public import Rename
@[expose] public section


/-! Convert independently ordered pivot support, exterior columns, and residual
    rows into one reindexed matrix. The bit of index zero is the first list
    position, as in MaskEncoding.lean. Equal masks need not have equal labels. -/
namespace Phase72
open Z15 Deletion Z15Review71

theorem realize_orders (M : Mat) (a : I) (R C D : List I)
    (hr : R.Perm (allLines.erase a)) (hc : C.Perm (inside M a)) (hd : D.Perm (outside M a)) :
    ∃ r c : I → I, (allLines.map r).Perm allLines ∧ (allLines.map c).Perm allLines ∧
      r 0 = a ∧ (allLines.erase 0).map r = R ∧
      (inside (rename M r c) 0).map c = C ∧ (outside (rename M r c) 0).map c = D := by
  have pr := (hr.cons a).trans (List.perm_cons_erase (memAll a)).symm
  have pc := (hc.append hd).trans (List.filter_append_perm (M a) allLines)
  obtain ⟨r,er⟩ := order_map pr
  obtain ⟨c,ec⟩ := order_map pc
  have er' : r 0 :: (allLines.erase 0).map r = a :: R := er
  obtain ⟨r0,rR⟩ := List.cons.inj er'
  refine ⟨r,c,er.symm ▸ pr,ec.symm ▸ pc,r0,rR,?_,?_⟩
  · have filtC : C.filter (M a) = C :=
      List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp (hc.mem_iff.mp h)).2
    have filtD : D.filter (M a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      have b := (List.mem_filter.mp (hd.mem_iff.mp hj)).2
      simpa using b
    unfold inside rename
    rw [r0]
    change ((allLines.filter (M a ∘ c)).map c) = C
    rw [← List.filter_map,ec,List.filter_append,filtC,filtD,List.append_nil]
  · let f := fun j => !(M a j)
    have filtC : C.filter f = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      have b := (List.mem_filter.mp (hc.mem_iff.mp hj)).2
      simp only [f,b,Bool.not_true]
      decide
    have filtD : D.filter f = D :=
      List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp (hd.mem_iff.mp h)).2
    unfold outside rename
    rw [r0]
    change ((allLines.filter (f ∘ c)).map c) = D
    rw [← List.filter_map,ec,List.filter_append,filtC,filtD,List.nil_append]

theorem pack_map (p : I → Bool) (r : I → I) (L : List I) :
    pack p (L.map r) = pack (fun i => p (r i)) L := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons,pack,pack,ih]

theorem zeros_rename (M : Mat) (r c : I → I) (C : List I)
    (hc : (inside (rename M r c) 0).map c = C) (i : I) :
    zeros (rename M r c) 0 i = pack (fun j => !(M (r i) j)) C := by
  rw [← hc,pack_map]
  rfl

theorem ones_rename (M : Mat) (r c : I → I) (R : List I)
    (hr : (allLines.erase 0).map r = R) (j : I) :
    ones (rename M r c) 0 j = pack (fun i => M i (c j)) R := by
  rw [← hr,pack_map]
  rfl

theorem zeros_vector (M : Mat) (r c : I → I) (R C : List I)
    (hr : (allLines.erase 0).map r = R)
    (hc : (inside (rename M r c) 0).map c = C) :
    (allLines.erase 0).map (zeros (rename M r c) 0) =
      R.map (fun i => pack (fun j => !(M i j)) C) := by
  rw [← hr,List.map_map]
  exact List.map_congr_left fun i _ => zeros_rename M r c C hc i

theorem ones_vector (M : Mat) (r c : I → I) (R D : List I)
    (hr : (allLines.erase 0).map r = R)
    (hd : (outside (rename M r c) 0).map c = D) :
    (outside (rename M r c) 0).map (ones (rename M r c) 0) =
      D.map (fun j => pack (fun i => M i j) R) := by
  rw [← hd,List.map_map]
  exact List.map_congr_left fun j _ => ones_rename M r c R hr j

end Phase72
