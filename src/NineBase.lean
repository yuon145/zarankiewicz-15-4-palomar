module
public import Pivot
@[expose] public section

namespace Nine
open Z15 Deletion
def highs (M : Mat) := allLines.filter fun i => row M allLines i == 11
def lows (M : Mat) := allLines.filter fun i => row M allLines i == 9
def outside (M : Mat) (i : I) := allLines.filter fun j => !(M i j)
def Rule (M : Mat) := ∀ i, row M allLines i = 11 → 42 ≤ total (outside M i) (col M allLines)
theorem mem_high (M : Mat) (i : I) : i ∈ highs M ↔ row M allLines i = 11 := by
  simp [highs,memAll]
theorem mem_low (M : Mat) (i : I) : i ∈ lows M ↔ row M allLines i = 9 := by
  simp [lows,memAll]
theorem mem_out (M : Mat) (i j : I) : j ∈ outside M i ↔ M i j = false := by
  simp [outside,memAll]
theorem count (L : List I) (p : I → Bool) :
    total L (fun i => if p i then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    cases h : p i <;> simp [h,List.filter,ih,Nat.add_comm]
theorem partition (L : List I) (p : I → Bool) (f : I → Nat) :
    total (L.filter p) f + total (L.filter fun i => !(p i)) f = total L f := by
  induction L with
  | nil => simp
  | cons i L ih =>
    cases h : p i <;> simp only [h,List.filter, Bool.not_true, Bool.not_false,
       tot_cons] <;> omega
theorem out_four (M : Mat) (i : I) (hi : row M allLines i = 11) : (outside M i).length = 4 := by
  have p := partition allLines (M i) (fun _ => 1)
  rw [tot_const,tot_const,tot_const,show allLines.length = 15 from List.length_finRange] at p
  rw [count_bit] at hi
  unfold outside
  omega
variable {M : Mat}
theorem trans (h : Regular M 11 11) : Regular (transpose M) 11 11 := by
  refine ⟨⟨safe_transpose M h.1.1,(count_transpose M).trans h.1.2⟩,⟨h.2.1.2,h.2.1.1⟩,?_,⟨h.2.2.2.2,h.2.2.2.1⟩⟩
  exact fun a => h.2.2.1 ⟨a.2,a.1⟩
theorem low_count (h : Regular M 11 11) : (lows M).length = 4 + (highs M).length := by
  have e := congr_total (L:=allLines)
    (f:=fun i => row M allLines i + if row M allLines i == 9 then 1 else 0)
    (g:=fun i => 10 + if row M allLines i == 11 then 1 else 0)
    (fun i _ => by
      have := h.2.1.1 i
      have := h.2.2.2.1 i
      simp only [beq_iff_eq]
      split <;> split <;> omega)
  rw [tot_add,tot_add,tot_const,show allLines.length = 15 from List.length_finRange,
      count,count,show total allLines (row M allLines) = 146 from h.1.2] at e
  unfold lows highs
  omega
end Nine
