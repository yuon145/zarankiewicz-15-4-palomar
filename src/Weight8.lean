module
public import Split
@[expose] public section


/-!
A trimming argument that preserves the whole degree band [9,10].
Whenever weight is above 140 every row of degree ten meets a column of
degree ten. Clearing such an entry never decreases a degree below nine.
No deleted-submatrix bound enters this argument.
-/
namespace EightB
open Z15 Deletion

theorem incident_tens {M : Mat} (cap : Cap M 10) (large : 140 < weight M) :
    ∃ i j, M i j = true ∧ row M allLines i = 10 ∧ col M allLines j = 10 := by
  have ten : ∃ i, row M allLines i = 10 := by
    apply Classical.byContradiction
    intro no
    have up : ∀ i ∈ allLines, row M allLines i ≤ 9 := by
      intro i _
      have h := cap.1 i
      have n : row M allLines i ≠ 10 := fun e => no ⟨i,e⟩
      omega
    have h := upper (g := fun _ => 9) up
    rw [tot_const,show allLines.length = 15 from List.length_finRange] at h
    unfold weight at large
    omega
  obtain ⟨i,hi⟩ := ten
  apply Classical.byContradiction
  intro no
  have up : ∀ j ∈ allLines, col M allLines j + bit M i j ≤ 10 := by
    intro j _
    have h := cap.2 j
    unfold bit
    split
    · rename_i e
      have n : col M allLines j ≠ 10 := fun t => no ⟨i,j,e,hi,t⟩
      omega
    · rw [Nat.add_zero]; exact h
  have h := upper (f := fun j => col M allLines j + bit M i j) (g := fun _ => 10) up
  have rev : total allLines (col M allLines) = weight M :=
    (exchange allLines allLines (bit M)).symm
  rw [tot_add,rev,tot_const,show allLines.length = 15 from List.length_finRange] at h
  unfold row at hi
  omega

theorem clear_band {M : Mat} (low : MinNine M) (cap : Cap M 10)
    {i j : I} (b : M i j = true) (r : row M allLines i = 10) (c : col M allLines j = 10) :
    MinNine (clear M i j) ∧ Cap (clear M i j) 10 := by
  have hr (x : I) : 9 ≤ row (clear M i j) allLines x ∧ row (clear M i j) allLines x ≤ 10 := by
    by_cases e : x = i
    · subst x
      have same : total (allLines.erase j) (bit M i) =
          total (allLines.erase j) (bit (clear M i j) i) := by
        apply congr_total
        intro y hy
        have ne := (nodupAll.mem_erase_iff.mp hy).1
        simp [bit,clear,ne]
      have changed : row M allLines i = row (clear M i j) allLines i + 1 := by
        unfold row
        rw [peel (memAll j) (bit M i),peel (memAll j) (bit (clear M i j) i),same]
        simp [bit,clear,b,Nat.add_comm]
      omega
    · have eq : row (clear M i j) allLines x = row M allLines x := by
        unfold row
        apply congr_total
        intro y _
        simp [bit,clear,e]
      rw [eq]
      exact ⟨low.1 x,cap.1 x⟩
  have hc (y : I) : 9 ≤ col (clear M i j) allLines y ∧ col (clear M i j) allLines y ≤ 10 := by
    by_cases e : y = j
    · subst y
      have same : total (allLines.erase i) (fun x => bit M x j) =
          total (allLines.erase i) (fun x => bit (clear M i j) x j) := by
        apply congr_total
        intro x hx
        have ne := (nodupAll.mem_erase_iff.mp hx).1
        simp [bit,clear,ne]
      have changed : col M allLines j = col (clear M i j) allLines j + 1 := by
        unfold col
        rw [peel (memAll i) (fun x => bit M x j),
            peel (memAll i) (fun x => bit (clear M i j) x j),same]
        simp [bit,clear,b,Nat.add_comm]
      omega
    · have eq : col (clear M i j) allLines y = col M allLines y := by
        unfold col
        apply congr_total
        intro x _
        simp [bit,clear,e]
      rw [eq]
      exact ⟨low.2 y,cap.2 y⟩
  exact ⟨⟨fun x => (hr x).1,fun y => (hc y).1⟩,⟨fun x => (hr x).2,fun y => (hc y).2⟩⟩

theorem trim_band (d : Nat) (M : Mat) (safe : NoFour M) (low : MinNine M) (cap : Cap M 10)
    (wt : weight M = 146 + d) : ∃ N, Regular N 10 10 := by
  induction d generalizing M with
  | zero => exact ⟨M,⟨safe,wt⟩,low,exceeds9 M wt,cap⟩
  | succ d ih =>
    obtain ⟨i,j,b,r,c⟩ := incident_tens cap (by omega)
    obtain ⟨lo,up⟩ := clear_band low cap b r c
    have t := clear_weight b
    exact ih _ (clear_safe safe i j) lo up (by omega)

theorem regular_band (ten : ¬ ∃ M, Deletion.Regular M 10 10)
    (M : Z15.Mat) (safe : Z15.NoFour M) (low : Deletion.MinNine M)
    (cap : Deletion.Cap M 10) : Z15.weight M ≤ 145 := by
  apply Nat.le_of_not_gt
  intro big
  exact ten (trim_band (weight M - 146) M safe low cap (by omega))

end EightB
#print axioms EightB.regular_band
