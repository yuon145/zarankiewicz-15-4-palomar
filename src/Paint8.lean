module
public import Basic8
@[expose] public section


namespace EightB
open ClearBits

def fill (n x : Nat) : Nat := if x.testBit n then 1 else 0

theorem bits_succ (n x : Nat) :
    bits (n+1) x = bits n x + fill n x := by
  simp only [bits, List.range_succ,List.filter_append,List.length_append,fill]
  split <;> simp_all

theorem bits_mod (n x : Nat) : bits n (x % 2^n) = bits n x := by
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  rw [Nat.testBit_mod_two_pow,decide_eq_true (List.mem_range.mp hj),Bool.true_and]

def paint : Nat → Nat → Nat → Nat
  | 0,_,r => if r = 0 then 1 else 0
  | n+1,x,r =>
    let v := x % 2^n
    (paint n v (r - fill n x) &&& (2^(2^n)-1)) |||
    (paint n v (r - 1) <<< (2^n))

theorem or_mod (x y n : Nat) :
    bits n (x % 2^n ||| y % 2^n) = bits n (x ||| y) := by
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,decide_eq_true (List.mem_range.mp hj),Bool.true_and]

theorem paint_correct (n x r y : Nat) (h : y < 2^n) :
    (paint n x r).testBit y = true ↔ r ≤ bits n (x ||| y) := by
  induction n generalizing x y r with
  | zero =>
    have : y = 0 := by simp at h; omega
    subst y
    by_cases e : r = 0 <;> simp [e,paint,bits]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have pos : 0 < 2^n := Nat.two_pow_pos n
    rw [paint,bits_succ, Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft]
    have go (t : Nat) :
        (paint n (x % 2^n) t).testBit (y % 2^n) = true ↔ t ≤ bits n (x ||| y) :=
      (ih _ t _ (Nat.mod_lt _ pos)).trans (by rw [or_mod])
    by_cases hy : y < 2^n
    · rw [Nat.mod_eq_of_lt hy] at go
      have nt : ¬ y ≥ 2^n := by omega
      have eq : fill n (x ||| y) = fill n x := by
        simp [fill,Nat.testBit_or,Nat.testBit_lt_two_pow hy]
      simp only [decide_eq_true hy,decide_eq_false nt,Bool.and_true,Bool.false_and,
        Bool.or_false,go,eq]
      omega
    · have hge : y ≥ 2^n := by omega
      have hmod : y % 2^n = y - 2^n := by
        rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt (by omega : y - 2^n < 2^n)]
      rw [hmod] at go
      have ty : y.testBit n = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : y / 2^n = 1 := by
          exact Nat.div_eq_of_lt_le (by simpa using hge) (by simpa [Nat.mul_comm] using h)
        simp [hd]
      have eq : fill n (x ||| y) = 1 := by simp [fill,Nat.testBit_or,ty]
      simp only [decide_eq_false hy,decide_eq_true hge,Bool.and_false,Bool.true_and,
        Bool.false_or,go,eq]
      omega

theorem pc_eq10 (x : Nat) (hx : x < 1024) : pc x = bits 10 x := by
  change bits (13+1) x = _
  have e : ∀ n, 10 ≤ n → fill n x = 0 := by
    intro n h
    have e : x < 2^n := Nat.lt_of_lt_of_le (show x < 2^10 from hx)
      (Nat.pow_le_pow_right (by decide) h)
    simp [fill,Nat.testBit_lt_two_pow e]
  rw [bits_succ,show 13 = 12+1 by rfl,bits_succ,show 12 = 11+1 by rfl,bits_succ,
      show 11 = 10+1 by rfl,bits_succ]
  simp [e _ (by decide : 10 ≤ 10), e _ (by decide : 10 ≤ 11),
        e _ (by decide : 10 ≤ 12), e _ (by decide : 10 ≤ 13)]

theorem pc_le_or (x y n : Nat) : bits n x ≤ bits n (x ||| y) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits_succ,bits_succ]
    apply Nat.add_le_add ih
    simp only [fill,Nat.testBit_or]
    cases x.testBit n <;> simp

theorem bits_or_eq (x y n : Nat) (e : bits n (x ||| y) ≤ bits n x) :
    ∀ i < n, (x ||| y).testBit i = x.testBit i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mono := pc_le_or x y n
    rw [bits_succ,bits_succ] at e
    have f : fill n x ≤ fill n (x ||| y) := by
      simp only [fill,Nat.testBit_or]
      cases x.testBit n <;> simp
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih (by omega) _ h
    · have eq : fill i x = fill i (x ||| y) := by omega
      unfold fill at eq
      split at eq <;> split at eq <;> simp_all

end EightB
