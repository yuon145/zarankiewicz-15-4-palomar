module
public import TenPivot
public import Select
public import Mark
@[expose] public section


/-! Structural reduction for a hypothetical 146-entry matrix of maximum degree ten.
The large finite enumeration is not imported here. -/
namespace TenReduction
open Z15 Deletion TenCount TenPivot TenMark
variable {M : Mat}

def Mandatory (M : Mat) (a i : I) : Prop :=
  row M (L M a) i = 2 ∨ (row M (L M a) i = 0 ∧ row M (inside M a) i ≤ 5)

def Signature (M : Mat) (a : I) : Prop :=
  (L M a).length = 3 ∧ (U M a).length = 4 ∧
  (∀ j ∈ inside M a, (j ∈ L M a → col M (U M a) j ≤ 1) ∧
    (j ∉ L M a → col M (U M a) j = 3)) ∧
  ∃ j, j ∉ inside M a ∧ col M allLines j = 9 ∧
    ∀ i, Mandatory M a i → M i j = true

def PivotData (M : Mat) (a : I) : Prop :=
  Good M a ∧ Projected M a ∧
  (total (rest a) (row M (inside M a)) = 87 → Signature M a)

theorem rigid_case (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
    (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j) :
    ∃ a, PivotData M a := by
  obtain ⟨a,b,j,ha,hb,zb,hj,hj1,miss,b6⟩ := select_pivot h hr hc
  have ka := (rigid_rows h hr).2.2 a ha
  have sur : baseline M j < col M (lowRows M) j := by simp [baseline,hj,hj1]
  have low := low_overlap_bound h hc a ha ka j sur miss
  have good : Good M a := by
    refine ⟨ha,Nat.le_of_eq ka,?_⟩
    intro _
    apply Classical.byContradiction
    intro bad
    have le := upper (s := lowRows M) (f := fun _ => 6) (g := row M (inside M a))
      (fun i hi => by
        have eq := (mem_lowRows _).mp hi
        have ne : i ≠ a := fun e => by rw [e,ha] at eq; exact (by decide : (10 : Nat) ≠ 9) eq
        have ex : i ∈ rest a := nodupAll.mem_erase_iff.mpr ⟨ne,memAll i⟩
        exact Nat.le_of_not_gt fun e => bad ⟨i,ex,Nat.le_of_lt_succ e⟩)
    rw [tot_const,lowRows_len h] at le
    change total (lowRows M) (row M (inside M a)) ≤ 23 at low
    omega
  have nj : j ∉ inside M a := fun e => Bool.noConfusion (miss.symm.trans (List.mem_filter.mp e).2)
  have lj := (mem_lowCols _).mpr hj
  refine ⟨a,good,projected h good,fun _ =>
    ⟨L_len h hr a ha,U_len h hr a ha,signature h hr hc a ha,j,nj,hj,?_⟩⟩
  intro i hi
  have eq := outside_split h hr a ha j lj nj i
  rcases hi with two | ⟨zero,le⟩
  · have max := h.2.2.2.1 i
    have min := h.2.1.1 i
    have ne : row M allLines i ≠ 9 := fun e => by
      have := (mark_iff h hr a ha i).mpr e
      omega
    exact (outside_iff h hr a ha j lj nj i (by omega)).mpr two
  · have ib : i ≠ b := by
      intro e
      subst i
      change 6 ≤ row M (inside M a) b at b6
      omega
    have need := hits_low h i b ib
    have lo := h.2.1.1 i
    cases hit : M i j
    · simp only [bit,hit,Bool.false_eq_true,↓reduceIte] at eq
      omega
    · rfl

theorem small_case (h : Regular M 10 10) (a : I) (ha : row M allLines a = 10)
    (hk : row M (lowCols M) a < 3) : PivotData M a := by
  have g : Good M a := ⟨ha,by omega,fun e => by omega⟩
  refine ⟨g,projected h g,?_⟩
  have eq := projected_mass h a ha
  unfold inside rest
  intro s
  omega

theorem normalize_ten (h : Regular M 10 10) :
    ∃ N, (N = M ∨ N = transpose M) ∧ Regular N 10 10 ∧ ∃ a, PivotData N a := by
  by_cases hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i
  · by_cases hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j
    · exact ⟨M,Or.inl rfl,h,rigid_case h hr hc⟩
    · apply Classical.byContradiction
      intro no
      apply hc
      intro j hj
      exact Nat.le_of_not_gt fun less => no ⟨transpose M,Or.inr rfl,transpose_regular h,
        j,small_case (transpose_regular h) j hj less⟩
  · apply Classical.byContradiction
    intro no
    apply hr
    intro i hi
    exact Nat.le_of_not_gt fun less => no ⟨M,Or.inl rfl,h,i,small_case h i hi less⟩

end TenReduction
#print axioms TenReduction.normalize_ten
