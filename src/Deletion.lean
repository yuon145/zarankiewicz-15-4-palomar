module
public import Common
@[expose] public section


/-! Restricting a 15 × 15 matrix to any 14 rows and 14 columns.
The external bound enters as an explicit argument to deleted_of_14 only. -/
namespace Deletion
open Z15

theorem lenErase (i : I) : (allLines.erase i).length = 14 := by
  rw [List.length_erase_of_mem (memAll i)]
  exact congrArg (fun n : Nat => n - 1) (show allLines.length = 15 from List.length_finRange)

/-- The kth surviving line, in the original order. -/
def keep (i : I) (k : Fin 14) : I :=
  (allLines.erase i).get (Fin.cast (lenErase i).symm k)

theorem map_keep (i : I) : (List.finRange 14).map (keep i) = allLines.erase i := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, lenErase]
  · intro k _ _
    rw [List.getElem_map, List.getElem_finRange]
    rfl

theorem keep_inj (i : I) {a b : Fin 14} (h : keep i a = keep i b) : a = b := by
  have pw := List.pairwise_iff_getElem.mp (nodupAll.erase i)
  have ha : a.val < (allLines.erase i).length := (Fin.cast (lenErase i).symm a).isLt
  have hb : b.val < (allLines.erase i).length := (Fin.cast (lenErase i).symm b).isLt
  rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
  · exact False.elim (pw _ _ ha hb lt h)
  · exact Fin.ext eq
  · exact False.elim (pw _ _ hb ha gt h.symm)

theorem nodup_keep (i : I) {R : List (Fin 14)} (hr : R.Nodup) :
    (R.map (keep i)).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (keep_inj i eq)) hr)

def restrict14 (M : Mat) (i j : I) : Fin 14 → Fin 14 → Bool :=
  fun r c => M (keep i r) (keep j c)

/-- Any forbidden rectangle lifts to one in the original matrix. -/
theorem lift_rect (M : Mat) (i j : I) (h : HasRect (restrict14 M i j)) : HasRect M := by
  obtain ⟨R, C, hr, hc, lr, lc, hall⟩ := h
  refine ⟨R.map (keep i), C.map (keep j), nodup_keep i hr, nodup_keep j hc,
    by rw [List.length_map, lr], by rw [List.length_map, lc], ?_⟩
  intro r hr' c hc'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
  exact hall x hx y hy

theorem restrict_count (M : Mat) (i j : I) :
    rawWeight (restrict14 M i j) =
      total (allLines.erase i) (row M (allLines.erase j)) := by
  rw [← map_keep i, ← map_keep j]
  simp only [total, row, List.map_map, Function.comp_def, rawWeight, bit, restrict14]
  rfl

theorem deleted_of_14 (h14 : Bound 14 129) (M : Mat) (safe : ¬ HasRect M) :
    DeletedBound129 M := by
  intro i j
  rw [← restrict_count]
  exact h14 _ (fun h => safe (lift_rect M i j h))

end Deletion
