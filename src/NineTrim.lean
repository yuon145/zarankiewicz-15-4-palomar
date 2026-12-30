module
public import NineBase
@[expose] public section


/-! Keep one designated row of degree 11 untouched while deleting
surplus entries. Only the band and mass assumptions are needed to
locate a removable 1. Clearing it also preserves NoFour.
The middle of clear_other is adapted from EightB.clear_band (Weight8). -/
namespace Nine
open Z15 Deletion
theorem spare {M : Mat} (a : I) (cap : Cap M 11) (big : 146 < weight M) :
    ∃ i j, i ≠ a ∧ M i j = true ∧ 10 ≤ row M allLines i ∧ 10 ≤ col M allLines j := by
  have other : ∃ i, i ≠ a ∧ 10 ≤ row M allLines i := by
    apply Classical.byContradiction
    intro no
    have up : ∀ i ∈ allLines.erase a, row M allLines i ≤ 9 := by
      intro i hi
      exact Nat.le_of_not_lt fun h => no ⟨i,(nodupAll.mem_erase_iff.mp hi).1,h⟩
    have h := upper (g := fun _ => 9) up
    rw [tot_const,List.length_erase_of_mem (memAll a),
      show allLines.length = 15 from List.length_finRange] at h
    unfold weight at big
    rw [peel (memAll a) (row M allLines)] at big
    have := cap.1 a
    omega
  obtain ⟨i,ne,hi⟩ := other
  apply Classical.byContradiction
  intro no
  have up : ∀ j ∈ allLines, col M allLines j + 2 * bit M i j ≤ 11 := by
    intro j _
    have h := cap.2 j
    unfold bit
    split
    · rename_i e
      have n : ¬10 ≤ col M allLines j := fun t => no ⟨i,j,ne,e,hi,t⟩
      omega
    · omega
  have h := upper (f := fun j => col M allLines j + 2 * bit M i j) (g := fun _ => 11) up
  have rev : total allLines (col M allLines) = weight M :=
    (exchange allLines allLines (bit M)).symm
  rw [tot_add,tot_mul,rev,tot_const,show allLines.length = 15 from List.length_finRange] at h
  unfold row at hi
  omega
theorem clear_other {M : Mat} (low : MinNine M) (cap : Cap M 11)
    {i j : I} (b : M i j = true) (r : 10 ≤ row M allLines i) (c : 10 ≤ col M allLines j) :
    MinNine (clear M i j) ∧ Cap (clear M i j) 11 := by
  have hr (x : I) : 9 ≤ row (clear M i j) allLines x ∧ row (clear M i j) allLines x ≤ 11 := by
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
      have := cap.1 i
      omega
    · have eq : row (clear M i j) allLines x = row M allLines x := by
        unfold row
        apply congr_total
        intro y _
        simp [bit,clear,e]
      rw [eq]
      exact ⟨low.1 x,cap.1 x⟩
  have hc (y : I) : 9 ≤ col (clear M i j) allLines y ∧ col (clear M i j) allLines y ≤ 11 := by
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
      have := cap.2 j
      omega
    · have eq : col (clear M i j) allLines y = col M allLines y := by
        unfold col
        apply congr_total
        intro x _
        simp [bit,clear,e]
      rw [eq]
      exact ⟨low.2 y,cap.2 y⟩
  exact ⟨⟨fun x => (hr x).1,fun y => (hc y).1⟩,⟨fun x => (hr x).2,fun y => (hc y).2⟩⟩

theorem keep_eleven (d : Nat) (M : Mat) (safe : NoFour M) (low : MinNine M)
    (cap : Cap M 11) (a : I) (ha : row M allLines a = 11)
    (wt : weight M = 146 + d) : ∃ N, Regular N 11 11 := by
  induction d generalizing M with
  | zero =>
    refine ⟨M,⟨safe,wt⟩,low,?_,cap⟩
    intro small
    have h : row M allLines a ≤ 10 := small.1 a
    omega
  | succ d ih =>
    obtain ⟨i,j,ne,b,r,c⟩ := spare a cap (by omega)
    obtain ⟨lo,up⟩ := clear_other low cap b r c
    have same : row (clear M i j) allLines a = row M allLines a := by
      apply congr_total
      intro y _
      simp [bit,clear,Ne.symm ne]
    have t := clear_weight b
    exact ih _ (clear_safe safe i j) lo up (same.trans ha) (by omega)

theorem trim11 (M : Mat) (safe : NoFour M) (low : MinNine M) (cap : Cap M 11)
    (large : ¬ Cap M 10) (wt : 146 ≤ weight M) : ∃ N, Regular N 11 11 := by
  by_cases r : ∃ i, row M allLines i = 11
  · obtain ⟨i,eq⟩ := r
    exact keep_eleven (weight M - 146) M safe low cap i eq (by omega)
  have c : ∃ j, col M allLines j = 11 := by
    apply Classical.byContradiction
    intro no
    apply large
    constructor
    · intro i
      have := cap.1 i
      have : row M allLines i ≠ 11 := fun e => r ⟨i,e⟩
      omega
    · intro j
      have := cap.2 j
      have : col M allLines j ≠ 11 := fun e => no ⟨j,e⟩
      omega
  obtain ⟨j,eq⟩ := c
  exact keep_eleven (weight M - 146) (transpose M) (safe_transpose M safe)
    ⟨low.2,low.1⟩ ⟨cap.2,cap.1⟩ j eq (by rw [count_transpose]; omega)
end Nine
#print axioms Nine.trim11
