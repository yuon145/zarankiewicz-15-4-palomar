module
public import ChooseMasks
public import ClearBits
@[expose] public section


/-!
A bitset of 14-row columns is a natural number with 2^14 possible positions.
Index x is the 14-bit support mask. Recurrences build the bitsets by
splitting on the highest row bit, without enumerating supports by hand.
-/
namespace Nine

def poolAux : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => poolAux n 0
  | n+1, k+1 => poolAux n (k+1) ||| (poolAux n k <<< (2^n))

theorem one_index (x : Nat) : (1 : Nat).testBit x = true ↔ x = 0 := by
  rw [show 1 = (2:Nat)^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem poolAux_bit (n k x : Nat) :
    (poolAux n k).testBit x = true ↔ x ∈ ChooseMasks.masks n k := by
  induction n generalizing x k with
  | zero =>
    cases k <;> simp [poolAux,ChooseMasks.masks,one_index]
  | succ n ih =>
    cases k with
    | zero => exact ih 0 x
    | succ k =>
      rw [poolAux,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq,ih,ih,ChooseMasks.masks,List.mem_append,List.mem_map]
      apply or_congr_right
      constructor
      · rintro ⟨le,mem⟩
        exact ⟨x - 2^n,mem,by omega⟩
      · rintro ⟨y,mem,rfl⟩
        exact ⟨by omega,by simpa using mem⟩

def pool (k : Nat) : Nat := poolAux 14 k

theorem pool_bit (k x : Nat) : (pool k).testBit x = true ↔
    x < 16384 ∧ ClearBits.pop x = k := by
  rw [pool,poolAux_bit,ChooseMasks.mem_masks]
  rfl

def superAux : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, q =>
    let t := superAux n q
    let u := t <<< (2^n)
    if q.testBit n then u else t ||| u

def includesLow (n q x : Nat) : Prop :=
  ∀ i, i < n → q.testBit i = true → x.testBit i = true

theorem includes_step (n q x : Nat) :
    includesLow (n+1) q x ↔ includesLow n q x ∧ (q.testBit n = true → x.testBit n = true) := by
  constructor
  · intro h
    exact ⟨fun i lt => h i (by omega), h n (by omega)⟩
  · rintro ⟨before,last⟩ i lt
    by_cases eq : i = n
    · subst i; exact last
    · exact before i (by omega)

theorem includes_low_shift (n q x : Nat) :
    includesLow n q (2^n + x) ↔ includesLow n q x := by
  constructor
  · intro h i hi b
    rw [← Nat.testBit_two_pow_add_gt hi x]
    exact h i hi b
  · intro h i hi b
    rw [Nat.testBit_two_pow_add_gt hi x]
    exact h i hi b

theorem superAux_step (n q x : Nat) :
    (superAux (n+1) q).testBit x = true ↔
      (q.testBit n = false ∧ (superAux n q).testBit x = true) ∨
      (2^n ≤ x ∧ (superAux n q).testBit (x - 2^n) = true) := by
  cases e : q.testBit n <;> simp [superAux,e,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem superAux_bit (n q x : Nat) :
    (superAux n q).testBit x = true ↔ x < 2^n ∧ includesLow n q x := by
  induction n generalizing x with
  | zero =>
    rw [superAux,one_index]
    simp [includesLow]
  | succ n ih =>
    rw [superAux_step,ih,ih,includes_step,Nat.two_pow_succ]
    by_cases low : x < 2^n
    · have high := Nat.testBit_lt_two_pow low
      have cap : x < 2^n + 2^n := by omega
      simp [low,high,show ¬ 2^n ≤ x by omega,cap,and_comm]
    · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      rw [includes_low_shift,Nat.testBit_two_pow_add_eq]
      by_cases b : y < 2^n
      · simp [low,b,Nat.testBit_lt_two_pow b]
      · simp [low,b]

def supers (q : Nat) : Nat := superAux 14 q

theorem super_bit (q x : Nat) (h : q < 16384) (b : x < 16384) :
    (supers q).testBit x = true ↔ x &&& q = q := by
  rw [supers,superAux_bit,and_iff_right (show x < 2^14 from b)]
  constructor
  · intro hl
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 14
    · cases e : q.testBit i with
      | false => simp
      | true => simp [hl i hi e]
    · have lt := Nat.lt_of_lt_of_le (show q < 2^14 from h)
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_lt hi))
      simp [Nat.testBit_lt_two_pow lt]
  · intro eq i _ hit
    have t := congrArg (fun z : Nat => z.testBit i) eq
    simpa only [Nat.testBit_and,hit,Bool.and_true] using t

end Nine
#print axioms Nine.pool_bit
#print axioms Nine.super_bit
