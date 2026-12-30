module
public import TenCount
@[expose] public section


/-!
Necessary local constraints on the projection away from a row of degree ten.
They hold for every such row, regardless of how the pivot is selected.
-/
namespace TenLocal
open Z15 Deletion TenCount
variable {M : Mat}

/-- Equality at six forces six distinct columns of degree nine.
There are only four such columns. -/
theorem global_triple5 (h : Regular M 10 10) (a x y : I)
    (ax : a ≠ x) (ya : y ≠ a) (yx : y ≠ x) :
    (tripleCols M a x y).length ≤ 5 := by
  have b := triple_at_most_six M h.1.1 h.2.1.2 a x y ax ya yx
  apply Nat.le_of_not_gt
  intro bad
  have exact6 : (tripleCols M a x y).length = 6 := by omega
  have allLow := (triple_equality M h.1.1 h.2.1.2 a x y ax ya yx exact6).2
  have sub : tripleCols M a x y ⊆ lowCols M :=
    fun j hj => (mem_lowCols j).mpr (allLow j hj)
  have nd : (tripleCols M a x y).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have le := nd.length_le_of_subset sub
  rw [lowCols_len h] at le
  omega

/-- At most five ones in any row can lie outside the selected columns. -/
theorem row_loss (M : Mat) (a : I) (ha : row M allLines a = 10) (x : I) :
    row M allLines x ≤ row M (allLines.filter (M a)) x + 5 := by
  have bd := upper (s := allLines)
    (f := fun j => bit M a j + bit M x j)
    (g := fun j => bit M a j * bit M x j + 1) (by
      intro j _
      cases ea : M a j <;> cases ex : M x j <;> simp [bit,ea,ex])
  rw [tot_add,tot_add,tot_const,show allLines.length = 15 from List.length_finRange] at bd
  rw [filter_row]
  unfold row at ha
  unfold row meet
  omega

theorem row4 (h : Regular M 10 10) (a : I) (ha : row M allLines a = 10) (x : I) :
    4 ≤ row M (allLines.filter (M a)) x := by
  have le := row_loss M a ha x
  have lo := h.2.1.1 x
  omega

theorem col89 (h : Regular M 10 10) (a j : I) (hj : j ∈ allLines.filter (M a)) :
    8 ≤ col M (allLines.erase a) j ∧ col M (allLines.erase a) j ≤ 9 := by
  have b : col M allLines j = bit M a j + col M (allLines.erase a) j := peel (memAll a) _
  have lo := h.2.1.2 j
  have hi := h.2.2.2.2 j
  simp only [bit,(List.mem_filter.mp hj).2,↓reduceIte] at b
  omega

theorem pair5 (h : Regular M 10 10) (a x y : I)
    (hx : x ∈ allLines.erase a) (hy : y ∈ allLines.erase a) (hxy : x ≠ y) :
    meet M (allLines.filter (M a)) x y ≤ 5 := by
  have xa := (nodupAll.mem_erase_iff.mp hx).1
  have ya := (nodupAll.mem_erase_iff.mp hy).1
  rw [← filter_row, List.filter_filter, count_bit]
  exact global_triple5 h x a y xa hxy.symm ya

theorem triple3 (h : Regular M 10 10) (a x y z : I)
    (hx : x ∈ allLines.erase a) (hy : y ∈ allLines.erase a) (hz : z ∈ allLines.erase a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    meet M ((allLines.filter (M a)).filter (M x)) y z ≤ 3 := by
  rw [List.filter_filter]
  exact h.1.1 x a y z (nodupAll.mem_erase_iff.mp hx).1
    hxy.symm (nodupAll.mem_erase_iff.mp hy).1
    hxz.symm (nodupAll.mem_erase_iff.mp hz).1 hyz

/-- All constraints here are necessary. This lemma does not assert the
nonexistence of the projection or the full fifteen-by-fifteen matrix. -/
def Local (M : Mat) (R C : List I) : Prop :=
  (∀ x ∈ R, 4 ≤ row M C x) ∧
  (∀ j ∈ C, 8 ≤ col M R j ∧ col M R j ≤ 9) ∧
  (∀ x ∈ R, ∀ y ∈ R, x ≠ y → meet M C x y ≤ 5) ∧
  (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z →
    meet M (C.filter (M x)) y z ≤ 3)

theorem local_conditions (h : Regular M 10 10) (a : I) (ha : row M allLines a = 10) :
    Local M (allLines.erase a) (allLines.filter (M a)) :=
  ⟨fun x _ => row4 h a ha x, col89 h a, fun x hx y hy => pair5 h a x y hx hy,
   fun x hx y hy z hz => triple3 h a x y z hx hy hz⟩

end TenLocal
#print axioms TenLocal.local_conditions
