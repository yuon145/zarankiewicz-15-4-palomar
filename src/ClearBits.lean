module
public import Std
@[expose] public section


/-! Correctness of the three-bit threshold test for fourteen-bit masks.
The proof below works at every bit width and every threshold. -/
namespace ClearBits

def pop (x : Nat) := ((List.range 14).filter (fun j => x.testBit j)).length
def clear (x : Nat) := x &&& (x-1)

def bits (n x : Nat) := ((List.range n).filter x.testBit).length

def repeatClear : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => repeatClear k (clear x)

theorem even (x : Nat) : clear (2*x) = 2 * clear x := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [clear]
  | succ j =>
    rw [clear,Nat.testBit_and,clear]
    simp only [Nat.testBit_succ]
    rw [show 2*x/2 = x by omega, show (2*x-1)/2 = x-1 by omega,
      show 2*(x &&& (x-1))/2 = x &&& (x-1) by omega,Nat.testBit_and]

theorem odd (x : Nat) : clear (2*x+1) = 2*x := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [clear]
  | succ j =>
    rw [clear,Nat.testBit_and,Nat.add_sub_cancel]
    simp only [Nat.testBit_succ]
    rw [show (2*x+1)/2 = x by omega,show 2*x/2 = x by omega,Bool.and_self]

theorem twice (k x : Nat) : repeatClear k (2*x) = 2 * repeatClear k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [repeatClear,even,ih,repeatClear]

theorem count_step (n x : Nat) :
    bits (n+1) x = bits n (x/2) + x%2 := by
  have eq : x.testBit ∘ Nat.succ = (x/2).testBit := funext (Nat.testBit_succ x)
  unfold bits
  rw [List.range_succ_eq_map]
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;>
    simp [List.filter,List.filter_map,eq,e]

theorem threshold (n k x : Nat) (hx : x < 2^n) :
    repeatClear k x = 0 ↔ bits n x ≤ k := by
  induction n generalizing x k with
  | zero =>
    rw [Nat.pow_zero] at hx
    have z : x = 0 := by omega
    have r : repeatClear k 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    simp [z,r,bits]
  | succ n ih =>
    rw [Nat.two_pow_succ] at hx
    have b : x/2 < 2^n := by omega
    rw [count_step]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · have u := ih k (x/2) b
      have r : repeatClear k x = 2 * repeatClear k (x/2) := by
        rw [←twice,show 2*(x/2) = x by omega]
      rw [e,r]
      omega
    · rw [e]
      cases k with
      | zero => rw [repeatClear]; omega
      | succ k =>
        have u := ih k (x/2) b
        have r : clear x = 2*(x/2) := by
          rw [←odd,show 2*(x/2)+1 = x by omega]
        rw [repeatClear,r,twice]
        omega

theorem three (x : Nat) (hx : x < 16384) :
    clear (clear (clear x)) = 0 ↔ pop x ≤ 3 := threshold 14 3 x hx

end ClearBits
#print axioms ClearBits.three
