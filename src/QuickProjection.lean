module
public import QuickDefs
@[expose] public section


/-! The table `project x B` substitutes i &&& x for bit index i.
Each omitted coordinate of x can be handled by copying the lower half
of every block. Only entries below 2^14 are used by the verifier. -/
namespace Quick74
open Phase72 Review73 Z15Review71

theorem axis_spec (n i : Nat) (hn : n < 14) (hi : i < 16384) :
    (zeroAxis n).testBit i = !i.testBit n := by
  have e : 2^n &&& i = if i.testBit n then 2^n else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : n = j
    · subst j
      cases h : i.testBit n <;> simp [h]
    · cases h' : i.testBit n <;> simp [h]
  have pc1 : pc 14 (2^n) = 1 :=
    (by decide +kernel : ∀ k : Fin 14, pc 14 (2^k.val) = 1) ⟨n,hn⟩
  apply Bool.eq_iff_iff.mpr
  rw [zeroAxis,Nat.one_shiftLeft,band_lt,e]
  cases i.testBit n <;> simp [hi,pc1,show pc 14 0 = 0 by decide]

theorem single_add (i n j : Nat) (h : i.testBit n = false) :
    (2^n+i).testBit j = (decide (n = j) || i.testBit j) := by
  induction n generalizing i j with
  | zero =>
    cases j with
    | zero => rw [Nat.testBit_two_pow_add_eq,h]; rfl
    | succ j =>
      rw [Nat.testBit_zero,decide_eq_false_iff_not] at h
      have same : (2^0+i)/2 = i/2 := by rw [Nat.pow_zero]; omega
      rw [Nat.testBit_succ,same,Nat.testBit_succ]
      simp
  | succ n ih =>
    rw [Nat.testBit_succ] at h
    cases j with
    | zero => rw [Nat.testBit_two_pow_add_gt (Nat.zero_lt_succ _)]; simp
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,Nat.pow_succ,Nat.mul_comm,
          Nat.mul_add_div (by decide : 0 < 2),ih _ _ h]
      simp

def shrink (n i : Nat) := if i.testBit n then i - 2^n else i

theorem shrink_le (n i : Nat) : shrink n i ≤ i := by
  unfold shrink
  split
  · exact Nat.sub_le _ _
  · exact Nat.le_refl _

theorem shrink_test (n i j : Nat) :
    (shrink n i).testBit j = (decide (n ≠ j) && i.testBit j) := by
  unfold shrink
  by_cases h : i.testBit n = true
  · have le : 2^n ≤ i := Nat.le_of_not_lt (fun e => by simp [Nat.testBit_lt_two_pow e] at h)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.testBit_two_pow_add_eq,Bool.not_eq_true'] at h
    rw [Nat.testBit_two_pow_add_eq,h,Bool.not_false, ite_eq_left (Eq.refl true),Nat.add_sub_cancel_left,single_add x n j h]
    by_cases hj : n = j
    · subst j; simp [h]
    · simp [hj]
  · by_cases hj : n = j
    · subst j; simp [h]
    · simp [h,hj]

theorem axis_step (n i B : Nat) (hn : n < 14) (hi : i < 16384) :
    (projectAxis n B).testBit i = B.testBit (shrink n i) := by
  rw [projectAxis,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,axis_spec n i hn hi,axis_spec n (i-2^n) hn (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  by_cases le : 2^n ≤ i
  · have e : (i-2^n).testBit n = !i.testBit n := by
      have g := Nat.testBit_two_pow_add_eq (i-2^n) n
      rw [Nat.add_sub_of_le le] at g
      rw [g,Bool.not_not]
    cases h : i.testBit n <;> simp [le,e,h,shrink]
  · simp [shrink,le,Nat.testBit_lt_two_pow (Nat.lt_of_not_ge le)]

def address (x : Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => address x n (if x.testBit n then i else shrink n i)

theorem address_bit (x n i j : Nat) :
    (address x n i).testBit j =
      (i.testBit j && (decide (n ≤ j) || x.testBit j)) := by
  induction n generalizing i with
  | zero => simp [address]
  | succ n ih =>
    rw [address,ih]
    rcases Nat.lt_trichotomy n j with lt|eq|gt
    · cases h : x.testBit n <;> simp [shrink_test,show n ≠ j by omega,show n+1 ≤ j by omega,show n ≤ j by omega]
    · subst j; cases h : x.testBit n <;> simp [shrink_test]
    · cases h : x.testBit n <;> simp [shrink_test,show n ≠ j by omega,show ¬n+1 ≤ j by omega,show ¬n ≤ j by omega]

theorem projectN_spec (x B n i : Nat) (hn : n ≤ 14) (hi : i < 16384) :
    (projectN x B n).testBit i = B.testBit (address x n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [projectN,address]
    cases h : x.testBit n
    · simp only [Bool.false_eq_true,ite_false]
      rw [axis_step n i _ hn hi,ih _ (by omega) (Nat.lt_of_le_of_lt (shrink_le _ _) hi)]
    · simp only [ite_true]
      exact ih i (by omega) hi

theorem project_spec (x B i : Nat) (hi : i < 16384) :
    (project x B).testBit i = B.testBit (x &&& i) := by
  rw [project,projectN_spec _ _ _ _ (by decide) hi]
  apply congrArg (Nat.testBit B)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [address_bit,Nat.testBit_and]
  by_cases h : 14 ≤ j
  · have lt : i < 2^j := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    simp [Nat.testBit_lt_two_pow lt]
  · simp [h,Bool.and_comm]

end Quick74
