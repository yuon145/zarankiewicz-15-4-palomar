module
public import Pivot
@[expose] public section


/-!
No enumeration is needed to count the line types and select a high pivot
seeing at most three low columns. Counts include multiplicity of equal rows.
-/
namespace TenCount
open Z15 Deletion

def lowCols (M : Mat) := allLines.filter (fun j => col M allLines j == 9)
def highCols (M : Mat) := allLines.filter (fun j => col M allLines j == 10)
def lowRows (M : Mat) := allLines.filter (fun i => row M allLines i == 9)
def highRows (M : Mat) := allLines.filter (fun i => row M allLines i == 10)

theorem sums_eq {s : List I} {f g : I → Nat} (p : ∀ x ∈ s, f x = g x) :
    total s f = total s g := by
  exact Nat.le_antisymm (upper fun x hx => Nat.le_of_eq (p x hx))
    (upper fun x hx => Nat.le_of_eq (p x hx).symm)

theorem counts {f : I → Nat} (lo : ∀ i, 9 ≤ f i) (hi : ∀ i, f i ≤ 10)
    (hw : total allLines f = 146) :
    (allLines.filter (fun i => f i == 9)).length = 4 ∧
    (allLines.filter (fun i => f i == 10)).length = 11 := by
  have h9 := sums_eq (s := allLines)
    (f := fun i => f i + if f i == 9 then 1 else 0) (g := fun _ => 10)
    (fun i _ => by
      have := lo i
      have := hi i
      simp only [beq_iff_eq]
      split <;> omega)
  have h10 := sums_eq (s := allLines)
    (f := fun i => 9 + if f i == 10 then 1 else 0) (g := f)
    (fun i _ => by
      have := lo i
      have := hi i
      simp only [beq_iff_eq]
      split <;> omega)
  have size : allLines.length = 15 := List.length_finRange
  rw [tot_add, hw, filter_count, tot_const, size] at h9
  rw [tot_add, tot_const, size, filter_count, hw] at h10
  omega

variable {M : Mat}

theorem row_counts (h : Regular M 10 10) :
    (lowRows M).length = 4 ∧ (highRows M).length = 11 :=
  counts (f := row M allLines) h.2.1.1 h.2.2.2.1 h.1.2

theorem col_counts (h : Regular M 10 10) :
    (lowCols M).length = 4 ∧ (highCols M).length = 11 :=
  counts (f := col M allLines) h.2.1.2 h.2.2.2.2
    ((mass M allLines allLines).symm.trans h.1.2)

theorem lowRows_len (h : Regular M 10 10) : (lowRows M).length = 4 := (row_counts h).1
theorem highRows_len (h : Regular M 10 10) : (highRows M).length = 11 := (row_counts h).2
theorem lowCols_len (h : Regular M 10 10) : (lowCols M).length = 4 := (col_counts h).1
theorem highCols_len (h : Regular M 10 10) : (highCols M).length = 11 := (col_counts h).2

@[simp] theorem mem_highRows (a : I) : a ∈ highRows M ↔ row M allLines a = 10 := by
  simp [highRows,memAll]
@[simp] theorem mem_lowRows (a : I) : a ∈ lowRows M ↔ row M allLines a = 9 := by
  simp [lowRows,memAll]
@[simp] theorem mem_highCols (j : I) : j ∈ highCols M ↔ col M allLines j = 10 := by
  simp [highCols,memAll]
@[simp] theorem mem_lowCols (j : I) : j ∈ lowCols M ↔ col M allLines j = 9 := by
  simp [lowCols,memAll]

theorem filter_total_le (s : List I) (p : I → Bool) (f : I → Nat) :
    total (s.filter p) f ≤ total s f := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    cases e : p a <;> simp only [List.filter, e, tot_cons] <;>
      omega

theorem lowCols_mass (h : Regular M 10 10) : total allLines (row M (lowCols M)) = 36 := by
  rw [mass, sums_eq (g := fun _ => 9) (fun j hj => (mem_lowCols j).mp hj),
    tot_const, lowCols_len h]

theorem pivot (h : Regular M 10 10) :
    ∃ a, row M allLines a = 10 ∧ row M (lowCols M) a ≤ 3 := by
  apply Classical.byContradiction
  intro bad
  have b := upper (s := highRows M) (f := fun _ => 4) (g := row M (lowCols M))
    (fun i hi => Nat.le_of_not_gt fun e => bad ⟨i,(mem_highRows _).mp hi,Nat.le_of_lt_succ e⟩)
  rw [tot_const, highRows_len h] at b
  have c : total (highRows M) (row M (lowCols M)) ≤ 36 :=
    Nat.le_trans (filter_total_le allLines _ _) (Nat.le_of_eq (lowCols_mass h))
  omega

theorem row_filter_cols (M : Mat) (C : List I) (a : I) : row M C a = (C.filter (M a)).length :=
  filter_count C (M a)

theorem projected_mass (h : Regular M 10 10) (a : I) (ha : row M allLines a = 10) :
    total (allLines.erase a) (row M (allLines.filter (M a))) + row M (lowCols M) a = 90 := by
  let C := allLines.filter (M a)
  have len : C.length = 10 := (row_filter_cols M allLines a).symm.trans ha
  have low : row M (lowCols M) a = (C.filter (fun j => col M allLines j == 9)).length := by
    rw [row_filter_cols]
    simp only [lowCols, C, List.filter_filter]
    simp only [Bool.and_comm]
  have q := sums_eq (s := C)
    (f := fun j => col M (allLines.erase a) j + if col M allLines j == 9 then 1 else 0)
    (g := fun _ => 9) (fun j hj => by
      have cp : col M allLines j = bit M a j + col M (allLines.erase a) j := peel (memAll a) _
      have hit : M a j = true := (List.mem_filter.mp hj).2
      have lo := h.2.1.2 j
      have hi := h.2.2.2.2 j
      simp only [bit,hit,↓reduceIte] at cp
      simp only [beq_iff_eq]
      split <;> omega)
  rw [tot_add, filter_count, tot_const, len, ← mass, ← low] at q
  exact q

end TenCount
