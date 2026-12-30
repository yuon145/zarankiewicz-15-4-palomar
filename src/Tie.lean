module
public import MaskEncoding
@[expose] public section


/-! Prefix-equality guard in degree8.cpp. In row masks a set bit denotes
a missing entry. At equal adjacent column prefixes the next pair must
not be (false,true), in order of *increasing* bit position.
The only tested bits are 0..6. Model the complement in unsigned 32-bit
representation. The bit-level invariant below has no input-size hypotheses. -/
namespace Phase72

def not32 (m : Nat) := m ^^^ (2 ^ 32 - 1)

def tieStep (t m : Nat) := t &&& not32 (m ^^^ (m >>> 1))

def tie (P : List Nat) := P.foldl tieStep 127

def tieOK (P : List Nat) (m : Nat) : Prop :=
  ((m >>> 1) &&& not32 m &&& tie P) = 0

def Tied (L : List Nat) : Prop :=
  ∀ P m S, L = P ++ m :: S → tieOK P m

theorem tie_append (P : List Nat) (m : Nat) :
    tie (P ++ [m]) = tieStep (tie P) m := by
  simp only [tie,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem tie_step_bit (t m k : Nat) (hk : k < 7) :
    (tieStep t m).testBit k = true ↔
      t.testBit k = true ∧ m.testBit k = m.testBit (k+1) := by
  have hk32 : k < 32 := by omega
  simp only [tieStep,not32,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.add_comm 1 k, decide_eq_true hk32, Bool.and_eq_true]
  cases m.testBit k <;> cases m.testBit (k+1) <;> simp

theorem fold_tie_bit (P : List Nat) (t k : Nat) (hk : k < 7) :
    (P.foldl tieStep t).testBit k = true ↔
      t.testBit k = true ∧ ∀ u ∈ P, u.testBit k = u.testBit (k+1) := by
  induction P generalizing t with
  | nil => simp
  | cons m P ih =>
    rw [List.foldl_cons, ih, tie_step_bit t m k hk]
    simp [and_assoc]

theorem fold_tie_le (P : List Nat) (t : Nat) : P.foldl tieStep t ≤ t := by
  induction P generalizing t with
  | nil => exact Nat.le_refl _
  | cons m P ih => exact Nat.le_trans (ih (tieStep t m)) Nat.and_le_left

theorem tie_le (P : List Nat) : tie P ≤ 127 := fold_tie_le P 127

theorem tie_bit (P : List Nat) (k : Nat) :
    (tie P).testBit k = true ↔
      k < 7 ∧ ∀ u ∈ P, u.testBit k = u.testBit (k+1) := by
  by_cases hk : k < 7
  · have init : Nat.testBit 127 k = true := by
      change Nat.testBit (2^7-1) k = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true hk]
    rw [tie,fold_tie_bit P 127 k hk]
    simp only [init,hk,true_and]
  · have low : tie P < 2 ^ k :=
      Nat.lt_of_lt_of_le (show tie P < 2^7 from Nat.lt_succ_of_le (tie_le P))
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow low,hk]

theorem tieOK_iff (P : List Nat) (m : Nat) :
    tieOK P m ↔ ∀ k : Nat, k < 7 →
      (∀ u ∈ P, u.testBit k = u.testBit (k+1)) →
      m.testBit k = false → m.testBit (k+1) = false := by
  have bad : ∀ k, ((m >>> 1) &&& not32 m &&& tie P).testBit k = true ↔
      ((m.testBit (k+1) = true ∧ m.testBit k = false) ∧
        k < 7 ∧ ∀ u ∈ P, u.testBit k = u.testBit (k+1)) := by
    intro k
    simp only [not32,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,Nat.add_comm 1 k,tie_bit]
    by_cases hk : k < 7
    · have hk32 : k < 32 := by omega
      simp [hk32]
    · simp [hk]
  constructor
  · intro h k hk hp h0
    apply Bool.eq_false_iff.mpr
    intro h1
    have e := (bad k).mpr ⟨⟨h1,h0⟩,hk,hp⟩
    rw [show ((m >>> 1) &&& not32 m &&& tie P) = 0 from h,Nat.zero_testBit] at e
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit,Bool.eq_false_iff]
    intro hk
    obtain ⟨⟨h1,h0⟩,lt,hp⟩ := (bad k).mp hk
    rw [h k lt hp h0] at h1
    contradiction

end Phase72
