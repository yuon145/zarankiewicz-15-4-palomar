module
public import FastExtend
@[expose] public section


namespace Review73
open Phase72 Z15Review71

def band : Nat → Nat → Nat → Bool → Nat
  | 0, _, d, b => if b == (d == 0) then 1 else 0
  | n+1, s, d, b =>
    let lo := band n s d b
    let hi := if s.testBit n then band n s (d-1) b else lo
    lo ||| (hi <<< (1 <<< n))

private theorem pc_lower (s m n k : Nat) (le : k ≤ n) :
    pc k (s &&& (2^n + m)) = pc k (s &&& m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Tab.pc_inc,Tab.pc_inc k (s &&& m),ih (by omega),Nat.testBit_and,Nat.testBit_and,
      Nat.testBit_two_pow_add_gt le]

private theorem pc_upper (s m n : Nat) (lt : m < 2^n) :
    pc (n+1) (s &&& (2^n + m)) =
      pc n (s &&& m) + (if s.testBit n then 1 else 0) := by
  rw [Tab.pc_inc,pc_lower s m n n (Nat.le_refl _),Nat.testBit_and,Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow lt]
  simp

private theorem band_step (n s d : Nat) (b : Bool) :
    band (n+1) s d b = band n s d b |||
      (band n s (d - (if s.testBit n then 1 else 0)) b <<< (2^n)) := by
  rw [band,Nat.one_shiftLeft]
  cases h : s.testBit n <;> simp

theorem band_spec (n s d m : Nat) (b : Bool) :
    (band n s d b).testBit m = true ↔ m < 2^n ∧
      (if b then d ≤ pc n (s &&& m) else pc n (s &&& m) < d) := by
  induction n generalizing d m with
  | zero =>
    cases b <;> cases m <;> cases d <;> simp [band,pc,Nat.testBit_succ]
  | succ n ih =>
    simp only [band_step,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,Nat.pow_succ]
    by_cases low : m < 2^n
    · rw [Tab.pc_inc,Nat.testBit_and,Nat.testBit_lt_two_pow low]
      simp [low,show ¬ m ≥ 2^n by omega,show m < 2^n * 2 by omega]
    · by_cases lim : m < 2^n * 2
      · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt low)
        have lt : x < 2^n := by omega
        rw [Nat.add_sub_cancel_left,pc_upper s x n lt]
        simp only [low,lim,lt,false_and,false_or,true_and,ge_iff_le,
          Nat.le_add_right]
        cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      · have h : ¬m - 2^n < 2^n := by omega
        simp [h,lim,low]

theorem band_lt (s d m : Nat) :
    (band 14 s d false).testBit m = true ↔ m < 16384 ∧ pc 14 (s &&& m) < d := by
  exact band_spec 14 s d m false

private theorem band_top (m : Nat) (h : m < 16384) : 16383 &&& m = m := by
  rw [Nat.and_comm,show (16383 : Nat) = 2^14-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

theorem band_hi (d m : Nat) :
    (band 14 16383 d true).testBit m = true ↔ m < 16384 ∧ d ≤ pc 14 m := by
  rw [band_spec,show 2^14 = (16384 : Nat) by decide]
  by_cases h : m < 16384
  · simp [h,band_top m h]
  · simp [h]

theorem band_lo (d m : Nat) :
    (band 14 16383 d false).testBit m = true ↔ m < 16384 ∧ pc 14 m < d := by
  rw [band_lt]
  by_cases h : m < 16384
  · simp [h,band_top m h]
  · simp [h]

end Review73
#print axioms Review73.band_hi
#print axioms Review73.band_lo
#print axioms Review73.band_lt
