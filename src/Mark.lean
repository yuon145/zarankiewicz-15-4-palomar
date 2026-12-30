module
public import Rigid
public import TenLocal
@[expose] public section


/-!
Recover the low rows from the fourteen-by-ten projection in the rigid
case. The two filters depend only on the incidence entries in that block.
-/
namespace TenMark
open Z15 Deletion TenCount

def L (M : Mat) (a : I) :=
  (allLines.filter (M a)).filter (fun j => col M (allLines.erase a) j == 8)

def U (M : Mat) (a : I) :=
  (allLines.erase a).filter (fun i => decide (row M (L M a) i ≤ 1))

/-- The erased row contributes exactly one in each of its ten columns. -/
theorem L_eq (M : Mat) (a : I) : L M a = (lowCols M).filter (M a) := by
  unfold L lowCols
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro j _
  have e : col M allLines j = bit M a j + col M (allLines.erase a) j := peel (memAll a) _
  cases hit : M a j
  · simp
  · simp only [bit,hit,↓reduceIte] at e
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_true, Bool.true_and, beq_iff_eq]
    omega

variable {M : Mat}
variable (h : Regular M 10 10)
variable (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
variable (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j)

include h hr in
theorem L_len (a : I) (ha : row M allLines a = 10) : (L M a).length = 3 := by
  rw [L_eq, ← row_filter_cols]
  exact (rigid_rows h hr).2.2 a ha

include h hr in
theorem outside_unique (a : I) (ha : row M allLines a = 10) :
    ∃ j, (lowCols M).filter (fun t => !(M a t)) = [j] := by
  apply List.length_eq_one_iff.mp
  have len := L_len h hr a ha
  rw [L_eq] at len
  have e := partition_sum (lowCols M) (M a) (fun t => !(M a t)) (fun _ => 1)
    (fun _ => rfl)
  rw [tot_const,tot_const,tot_const,lowCols_len h] at e
  omega

include h hr in
theorem outside_split (a : I) (ha : row M allLines a = 10)
    (j : I) (hj : j ∈ lowCols M) (miss : j ∉ allLines.filter (M a)) (i : I) :
    row M (L M a) i + bit M i j = row M (lowCols M) i := by
  obtain ⟨b,hb⟩ := outside_unique h hr a ha
  have miss' : M a j = false := by
    cases e : M a j
    · rfl
    · exact False.elim (miss (List.mem_filter.mpr ⟨memAll j,e⟩))
  have mem : j ∈ (lowCols M).filter (fun t => !(M a t)) :=
    List.mem_filter.mpr ⟨hj,by simp [miss']⟩
  rw [hb, List.mem_singleton] at mem
  subst b
  have e := partition_sum (lowCols M) (M a) (fun t => !(M a t)) (bit M i)
    (fun _ => rfl)
  rw [hb,tot_cons,tot_nil,Nat.add_zero, ← L_eq] at e
  exact e

include h hr in
theorem outside_iff (a : I) (ha : row M allLines a = 10)
    (j : I) (hj : j ∈ lowCols M) (miss : j ∉ allLines.filter (M a))
    (i : I) (hi : row M allLines i = 10) :
    M i j = true ↔ row M (L M a) i = 2 := by
  have e := outside_split h hr a ha j hj miss i
  rw [(rigid_rows h hr).2.2 i hi] at e
  cases hit : M i j <;> simp [hit,bit] at e ⊢ <;> omega

include h hr in
theorem mark_iff (a : I) (ha : row M allLines a = 10) (i : I) :
    row M (L M a) i ≤ 1 ↔ row M allLines i = 9 := by
  constructor
  · intro le
    obtain ⟨j,hj⟩ := outside_unique h hr a ha
    have mem : j ∈ (lowCols M).filter (fun t => !(M a t)) := by simp [hj]
    obtain ⟨lo,out⟩ := List.mem_filter.mp mem
    have miss : j ∉ allLines.filter (M a) := by
      intro hit
      simp [(List.mem_filter.mp hit).2] at out
    have e := outside_split h hr a ha j lo miss i
    have one : bit M i j ≤ 1 := by unfold bit; split <;> decide
    have mn := h.2.1.1 i
    have mx := h.2.2.2.1 i
    have low := hr i
    omega
  · intro hi
    rw [L_eq]
    exact Nat.le_trans (filter_total_le _ _ _) ((rigid_rows h hr).2.1 i hi)

/- Both lists inherit the original order of row indices. -/
include h hr in
theorem U_eq (a : I) (ha : row M allLines a = 10) : U M a = lowRows M := by
  have same : allLines.filter (fun i => decide (row M (L M a) i ≤ 1)) = lowRows M := by
    apply List.filter_congr
    intro i _
    rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq]
    exact mark_iff h hr a ha i
  unfold U
  rw [← List.erase_filter,same]
  exact List.erase_of_not_mem fun hlow => by
    have := (mem_lowRows a).mp hlow
    omega

include h hr in
theorem U_perm (a : I) (ha : row M allLines a = 10) : (U M a).Perm (lowRows M) :=
  List.Perm.of_eq (U_eq h hr a ha)

include h hr in
theorem U_len (a : I) (ha : row M allLines a = 10) : (U M a).length = 4 := by
  rw [U_eq h hr a ha,lowRows_len h]

include h hr in
theorem U_col (a : I) (ha : row M allLines a = 10) (j : I) :
    col M (U M a) j = col M (lowRows M) j := by
  rw [U_eq h hr a ha]

include h hr hc in
theorem signature (a : I) (ha : row M allLines a = 10)
    (j : I) (hj : j ∈ allLines.filter (M a)) :
    (j ∈ L M a → col M (U M a) j ≤ 1) ∧
    (j ∉ L M a → col M (U M a) j = 3) := by
  have hit := (List.mem_filter.mp hj).2
  rw [L_eq,U_col h hr a ha j]
  constructor
  · intro mem
    exact (rigid h hr hc).2.2.1 j ((mem_lowCols j).mp (List.mem_filter.mp mem).1)
  · intro miss
    have ne : col M allLines j ≠ 9 := fun e =>
      miss (List.mem_filter.mpr ⟨(mem_lowCols j).mpr e,hit⟩)
    have lo := h.2.1.2 j
    have hi := h.2.2.2.2 j
    exact (rigid h hr hc).2.2.2.2 j (by omega)

end TenMark
#print axioms TenMark.signature
#print axioms TenMark.outside_iff
