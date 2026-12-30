module
public import WTable
public import NineSound
public import WInner
@[expose] public section

namespace Nine.Wide

/- The previous exterior checker deals with four columns outside an
eleven-one pivot. We add a second test for a column *through* the pivot.
A forbidden triple of rows has three other columns in common. -/
structure Cert where
  cuts : List Nat
  allow : Nat
  pairs : List Nat
  plans : List (List Nat × Pr)

def test3 (C : List Nat) (t : Nat) : Bool :=
  let q := qset t
  decide (ii t < jj t) && decide (jj t < kk t) && decide (kk t < C.length) &&
    decide (q < 16384) && !(ClearBits.repeatClear 2 q == 0) &&
    ((C[ii t]! &&& (C[jj t]! &&& C[kk t]!)) &&& q == q)

def test2 (C : List Nat) (t : Nat) : Bool :=
  let q := qset t
  decide (ii t < jj t) && decide (jj t < C.length) &&
    decide (q < 16384) && !(ClearBits.repeatClear 3 q == 0) &&
    ((C[ii t]! &&& C[jj t]!) &&& q == q)

def p8 : Nat := pool 8 ||| pool 9 ||| pool 10 ||| pool 11 ||| pool 12
def p7 : Nat := p8 ||| pool 7 ||| pool 13 ||| pool 14

def patterns (k : Nat) : List (List Nat) :=
  if k = 60 then [[13,10,9,9],[12,11,9,9],[12,10,10,9],[11,11,10,9],[11,10,10,10]]
  else [[13,9,9,9],[12,10,9,9],[11,11,9,9],[11,10,10,9],[10,10,10,10]]

def extra (k : Nat) (x : Nat) (C : List Nat) (ps : List Nat) : Bool :=
  if x = 0 then true else
  (k == 60) && (ClearBits.pop x == 8) && ps.all (test2 (x::C)) && (p7 &&& ban ps == p7)

def testsOne (D : List Nat) (p : Cert) : Bool :=
  let k := cost D
  let C := columns D
  (k == 60 || k == 59) &&
  p.cuts.all (test3 C) &&
  ((p8 &&& (ban p.cuts ||| (1 <<< p.allow))) == p8) &&
  extra k p.allow C p.pairs &&
  (p.plans.map Prod.fst == patterns k) &&
  p.plans.all (fun z => checkAt C z.1 z.2)

def tests (i : Nat) : List Cert → Bool
 | [] => true
 | p::ps => testsOne (terminal i) p && tests (i+1) ps

def Verified (i j : Nat) : Prop :=
  ∀ k, i ≤ k → k < j → ∃ p, testsOne (terminal k) p = true

theorem tests_sound {i : Nat} (L : List Cert) (h : tests i L = true) :
    Verified i (i+L.length) := by
  induction L generalizing i with
  | nil => intro k a b; simp at b; omega
  | cons p L ih =>
    rw [tests,Bool.and_eq_true] at h
    intro k a b
    rw [List.length_cons] at b
    by_cases e : k = i
    · exact ⟨p, e.symm ▸ h.1⟩
    · exact ih h.2 k (by omega) (by omega)

theorem join {i j l : Nat} (x : Verified i j) (y : Verified j l) : Verified i l := by
  intro k a b
  by_cases e : k < j
  · exact x k a e
  · exact y k (by omega) b
end Nine.Wide
