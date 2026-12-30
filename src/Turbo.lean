module
public import FastGo
@[expose] public section


/-!
The masks in Levels record which columns have already missed at least
one, two, three, four and five entries. They are updated simultaneously
by a constant number of bitwise operations per chosen row. Keeping the
exact prefix for the later tests avoids any injectivity assumption.
-/
namespace Phase72
open Z15Review71

structure Levels where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  fifth : Nat

def Levels.zero : Levels := ⟨0,0,0,0,0⟩

@[inline] def Levels.push (s : Levels) (m : Nat) : Levels :=
  ⟨s.first ||| m,
   s.second ||| (s.first &&& m),
   s.third ||| (s.second &&& m),
   s.fourth ||| (s.third &&& m),
   s.fifth ||| (s.fourth &&& m)⟩

def Levels.Correct (s : Levels) (P : List Nat) : Prop :=
  ∀ k : Nat,
    (s.first.testBit k = true ↔ 1 ≤ countCol P k) ∧
    (s.second.testBit k = true ↔ 2 ≤ countCol P k) ∧
    (s.third.testBit k = true ↔ 3 ≤ countCol P k) ∧
    (s.fourth.testBit k = true ↔ 4 ≤ countCol P k) ∧
    (s.fifth.testBit k = true ↔ 5 ≤ countCol P k)

theorem Levels.initial : Levels.zero.Correct [] := by
  intro k
  simp [Levels.zero,countCol]

theorem Levels.advance {s : Levels} {P : List Nat} (h : s.Correct P) (m : Nat) :
    (s.push m).Correct (P ++ [m]) := by
  intro k
  obtain ⟨a,b,c,d,e⟩ := h k
  simp only [Levels.push,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    a,b,c,d,e,count_update]
  cases m.testBit k <;> simp <;> omega

theorem Levels.fold_correct (T : List Nat) (s : Levels) (P : List Nat) (h : s.Correct P) :
    (T.foldl Levels.push s).Correct (P ++ T) := by
  induction T generalizing s P with
  | nil => simpa using h
  | cons m T ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using
      ih (s.push m) (P ++ [m]) (Levels.advance h m)

theorem Levels.bad_eq {s : Levels} {P : List Nat} (h : s.Correct P) :
    s.fifth &&& 255 = bad P := by
  apply Nat.eq_of_testBit_eq
  intro k
  have cap : Nat.testBit 255 k = decide (k < 8) := Nat.testBit_two_pow_sub_one 8 k
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,cap,decide_eq_true_eq,
    (h k).2.2.2.2,bad_bit,and_comm]

def goLoop (done : List Nat → Bool) : Nat → List Nat → List Nat → Nat → Nat → Levels → Bool
  | 0, P, _, _, _, _ => done P
  | fuel+1, P, pool, left, t, s =>
    let badMask := s.fifth &&& 255
    pool.any fun m =>
      let w := pc8 m
      decide (w * (fuel + 1) ≤ left) &&
      decide (m &&& badMask = 0) &&
      decide (((m >>> 1) &&& not32 m &&& t) = 0) &&
      (if fuel = 0 then done (P ++ [m])
       else goLoop done fuel (P ++ [m]) (nextRowsFast P pool m fuel left)
         (left - w) (tieStep t m) (s.push m))

theorem goLoop_eq (done : List Nat → Bool) (n : Nat) (P pool : List Nat)
    (left : Nat) (s : Levels) (h : s.Correct P) :
    goLoop done n P pool left (tie P) s = goFast done n P pool left := by
  induction n generalizing P pool left s with
  | zero => rfl
  | succ n ih =>
    rw [goLoop,goFast,Levels.bad_eq h]
    apply List.any_congr rfl
    intro m
    by_cases zero : n = 0
    · subst n
      rfl
    · have e := ih (P ++ [m]) (nextRowsFast P pool m n left)
        (left - pc8 m) (s.push m) (Levels.advance h m)
      rw [tie_append] at e
      simp only [ite_eq_right zero,e]

def goTurbo (done : List Nat → Bool) (n : Nat) (P pool : List Nat) (left : Nat) :=
  goLoop done n P pool left (tie P) (P.foldl Levels.push Levels.zero)

theorem goTurbo_eq (done : List Nat → Bool) (n : Nat) (P pool : List Nat) (left : Nat) :
    goTurbo done n P pool left = go done n P pool left := by
  have h := Levels.fold_correct P Levels.zero [] Levels.initial
  exact (goLoop_eq done n P pool left _ h).trans (goFast_eq done n P pool left)

end Phase72
