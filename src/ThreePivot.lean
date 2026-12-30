module
public import TenCount
@[expose] public section


/-!
The difficult pivot case. All high lines see at least three low ones.
The four low rows put 36 ones across the columns, strictly more than
the baseline of three in each of the eleven high columns. Omit a column
with surplus by choosing a high row seeing exactly three low columns.
-/
namespace TenCount
open Z15 Deletion
variable {M : Mat}

theorem partition_sum (s : List I) (p q : I → Bool) (f : I → Nat)
    (part : ∀ i, q i = !(p i)) :
    total (s.filter p) f + total (s.filter q) f = total s f := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases hp : p i <;> simp only [List.filter,part,hp,Bool.not_true,Bool.not_false,tot_cons] <;>
      omega

theorem row_partition (h : Regular M 10 10) (f : I → Nat) :
    total (highRows M) f + total (lowRows M) f = total allLines f := by
  apply partition_sum
  intro i
  have lo := h.2.1.1 i
  have hi := h.2.2.2.1 i
  have e : row M allLines i = 9 ∨ row M allLines i = 10 := by omega
  rcases e with e|e <;> rw [e] <;> decide

theorem lowRows_mass (h : Regular M 10 10) :
    total allLines (col M (lowRows M)) = 36 := by
  rw [← mass, sums_eq (g := fun _ => 9) (fun i hi => (mem_lowRows i).mp hi),
    tot_const, lowRows_len h]

def baseline (M : Mat) (j : I) := if col M allLines j == 10 then 3 else 0

theorem baseline_sum (h : Regular M 10 10) : total allLines (baseline M) = 33 := by
  have eq := sums_eq (s := allLines) (f := baseline M)
    (g := fun j => 3 * if col M allLines j == 10 then 1 else 0)
    (fun j _ => by unfold baseline; split <;> decide)
  rw [tot_mul,filter_count] at eq
  change total allLines (baseline M) = 3 * (highCols M).length at eq
  rw [highCols_len h] at eq
  exact eq

theorem surplus (h : Regular M 10 10) :
    ∃ j, baseline M j < col M (lowRows M) j := by
  apply Classical.byContradiction
  intro bad
  have cap := upper (s := allLines) (f := col M (lowRows M)) (g := baseline M)
    (fun j _ => Nat.le_of_not_gt fun hj => bad ⟨j,hj⟩)
  rw [baseline_sum h,lowRows_mass h] at cap
  omega

/-- A high row missing the surplus column can be chosen with k = 3. -/
theorem omit_surplus (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
    (j : I) (hj : baseline M j < col M (lowRows M) j) :
    ∃ a, row M allLines a = 10 ∧ row M (lowCols M) a = 3 ∧ M a j = false := by
  apply Classical.byContradiction
  intro bad
  have le := upper (s := highRows M) (f := fun _ => 4)
    (g := fun i => row M (lowCols M) i + bit M i j)
    (fun i hi => by
      have hi' := (mem_highRows _).mp hi
      have := hr i hi'
      by_cases e : row M (lowCols M) i = 3
      · have hit : M i j = true := by
          cases hm : M i j
          · exact False.elim (bad ⟨i,hi',e,hm⟩)
          · rfl
        simp [e,bit,hit]
      · omega)
  rw [tot_const,highRows_len h,tot_add] at le
  change 11 * 4 ≤ total (highRows M) (row M (lowCols M)) + col M (highRows M) j at le
  have rows := row_partition h (row M (lowCols M))
  rw [lowCols_mass h, mass M (lowRows M) (lowCols M)] at rows
  have cols : col M (highRows M) j + col M (lowRows M) j = col M allLines j :=
    row_partition h (fun i => bit M i j)
  have lo := h.2.1.2 j
  have hi := h.2.2.2.2 j
  unfold baseline at hj
  simp only [beq_iff_eq] at hj
  split at hj
  · omega
  · have low : j ∈ lowCols M := (mem_lowCols j).mpr (by omega)
    rw [peel low] at rows
    omega

theorem baseline_inside (h : Regular M 10 10) (a : I)
    (ha : row M allLines a = 10) (hk : row M (lowCols M) a = 3) :
    total (allLines.filter (M a)) (baseline M) = 21 := by
  let C := allLines.filter (M a)
  have len : C.length = 10 := (row_filter_cols M allLines a).symm.trans ha
  have low : row M (lowCols M) a = (C.filter (fun j => col M allLines j == 9)).length := by
    rw [row_filter_cols]
    simp only [lowCols, C, List.filter_filter]
    simp only [Bool.and_comm]
  have eq := sums_eq (s := C)
    (f := fun j => baseline M j + 3 * if col M allLines j == 9 then 1 else 0)
    (g := fun _ => 3)
    (fun j _ => by
      have lo := h.2.1.2 j
      have hi := h.2.2.2.2 j
      have e : col M allLines j = 9 ∨ col M allLines j = 10 := by omega
      rcases e with e|e <;> simp [baseline,e])
  rw [tot_add,tot_mul,filter_count,← low,hk,tot_const,len] at eq
  change total C (baseline M) = 21
  omega

theorem low_overlap_bound (h : Regular M 10 10)
    (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j)
    (a : I) (ha : row M allLines a = 10) (hk : row M (lowCols M) a = 3)
    (j : I) (hj : baseline M j < col M (lowRows M) j) (miss : M a j = false) :
    total (lowRows M) (row M (allLines.filter (M a))) ≤ 23 := by
  let D := allLines.filter (fun t => !(M a t))
  have part (f : I → Nat) :
      total (allLines.filter (M a)) f + total D f = total allLines f :=
    partition_sum _ _ _ _ (fun _ => rfl)
  have dj : j ∈ D := List.mem_filter.mpr ⟨memAll j,by simp [miss]⟩
  have out := upper (s := D.erase j) (f := baseline M) (g := col M (lowRows M))
    (fun t _ => by
      unfold baseline
      simp only [beq_iff_eq]
      split
      · exact hc t (by assumption)
      · exact Nat.zero_le _)
  have base := part (baseline M)
  have real := part (col M (lowRows M))
  rw [baseline_inside h a ha hk,baseline_sum h,peel dj] at base
  rw [lowRows_mass h,peel dj] at real
  rw [mass]
  omega

theorem pivot_three (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
    (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j) :
    ∃ a b, row M allLines a = 10 ∧ row M (lowCols M) a = 3 ∧
      row M allLines b = 9 ∧ row M (allLines.filter (M a)) b ≤ 5 := by
  obtain ⟨j,hj⟩ := surplus h
  obtain ⟨a,ha,hk,miss⟩ := omit_surplus h hr j hj
  have sum := low_overlap_bound h hc a ha hk j hj miss
  apply Classical.byContradiction
  intro bad
  have le := upper (s := lowRows M) (f := fun _ => 6)
    (g := row M (allLines.filter (M a))) (fun i hi =>
      Nat.le_of_not_gt fun e => bad ⟨a,i,ha,hk,(mem_lowRows i).mp hi,Nat.le_of_lt_succ e⟩)
  rw [tot_const,lowRows_len h] at le
  omega

end TenCount
