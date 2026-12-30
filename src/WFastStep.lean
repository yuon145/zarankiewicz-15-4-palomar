module
public import WValid
public import WStep
public import NineIFast
@[expose] public section


/-! The accelerated filter agrees on all inputs, even non-masks.
Out-of-range requests fall back to the original definitions. -/
namespace Nine.Wide

def unSafe (t v : Nat) := if v < 2048 then unFast t v else un t v

theorem unSafe_eq (t v : Nat) : unSafe t v = un t v := by
  unfold unSafe
  split
  · exact unFast_eq _ _ (by assumption)
  · rfl

def planeSafe (j : Nat) := if j < 11 then planeFast j else plane j

theorem planeSafe_eq (j : Nat) : planeSafe j = plane j := by
  unfold planeSafe
  split
  · exact planeFast_eq _ (by assumption)
  · rfl

def startFast : Nat := (unFast 1 0) &&& ((unFast 7 0) ^^^ ((1 <<< 2048) - 1))

theorem startFast_eq : startFast = start := by
  rw [startFast,start,unFast_eq _ _ (by decide),unFast_eq _ _ (by decide)]

def earlierFast (x : Nat) : Nat :=
  (unFast (pc x + 1) 0) ||| (unFast (pc x) 0 &&& ((1 <<< (x+1)) - 1))

theorem earlierFast_eq (x : Nat) : earlierFast x = earlier x := by
  rw [earlierFast,earlier,unFast_eq _ _ (by decide),unFast_eq _ _ (by decide)]

def tripleCutsFast (x : Nat) : List Nat → Nat
  | [] => (1 <<< 2048) - 1
  | z::P => Nat.land (unSafe 8 (Nat.lor x z)) (tripleCutsFast x P)

theorem tripleCutsFast_eq (x : Nat) (P : List Nat) :
    tripleCutsFast x P = tripleCuts x P := by
  induction P with
  | nil => rfl
  | cons z P ih => rw [tripleCutsFast,tripleCuts,ih,unSafe_eq]; rfl

def stepFast (P : List Nat) (V x : Nat) : Nat :=
  Nat.land (Nat.land (Nat.land V (unSafe 5 x)) (earlierFast x)) (tripleCutsFast x P)

theorem stepFast_eq (P : List Nat) (V x : Nat) :
    stepFast P V x = step P V x := by
  rw [stepFast,step,unSafe_eq,earlierFast_eq,tripleCutsFast_eq]
  rfl

end Nine.Wide
#print axioms Nine.Wide.stepFast_eq
#print axioms Nine.Wide.planeSafe_eq
