module
public import QuickProof
@[expose] public section


/-! Any putative third column must lie in both one-step pools.
The intersection can be reused across siblings. It overestimates the real
pool so a nonempty answer must fall back to the exact verifier. -/
namespace Common74
open Phase72 Review73 Z15Review71 Quick74

def cap (s : State) (x y d : Nat) : Nat :=
  (advance s x).triples &&& (advance s y).triples &&& fastGE d

theorem empty_cap (s : State) (x y d : Nat) (h : cap s x y d = 0) :
    (advance (advance s x) y).triples &&& fastGE d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit]
  constructor
  · rintro ⟨hi,hd⟩
    have lt := hd
    rw [fastGE_spec,atLeast,band_hi] at lt
    change (((advance s x).triples &&& project y (s.pairs &&& project x s.singles))
      &&& orderQ y).testBit i = true at hi
    simp only [Nat.testBit_and,Bool.and_eq_true,project_spec y _ i lt.1] at hi
    have hm : (cap s x y d).testBit i = true := by
      have m : s.triples.testBit i = true := by
        have a := hi.1.1
        change ((s.triples &&& project x s.pairs) &&& orderQ x).testBit i = true at a
        simp only [Nat.testBit_and,Bool.and_eq_true] at a
        exact a.1.1
      rw [cap,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
      refine ⟨⟨hi.1.1,?_⟩,hd⟩
      change ((s.triples &&& project y s.pairs) &&& orderQ y).testBit i = true
      simp only [Nat.testBit_and,Bool.and_eq_true,project_spec y _ i lt.1]
      exact ⟨⟨m,hi.1.2.1⟩,hi.2⟩
    rwa [h,Nat.zero_testBit] at hm
  · simp

def checkPair (s : State) (x y need : Nat) (t : Cert) : Bool :=
  match t with
  | .node [] => cap s x y ((need+4)/5) == 0 ||
        verifyT 5 (advance (advance s x) y) need t
  | .node (_::_) => verifyT 5 (advance (advance s x) y) need t

theorem pair_eq (s : State) (x y need : Nat) (t : Cert) :
    checkPair s x y need t = verifyT 5 (advance (advance s x) y) need t := by
  cases t with
  | node ks =>
    cases ks with
    | cons => rfl
    | nil =>
      rw [checkPair]
      by_cases h : cap s x y ((need+4)/5) = 0
      · have e := empty_cap _ _ _ _ h
        rw [verifyT,e,h]
        rfl
      · simp only [beq_eq_false_iff_ne.mpr h,Bool.false_or]

def checkOne (s : State) (x need : Nat) : Cert → Bool
  | .node ks =>
    ((advance s x).triples &&& fastGE ((need+5)/6) == maskSet (ks.map Prod.fst)) &&
      ks.all (fun e => checkPair s x e.1 (need - pc 14 e.1) e.2)

theorem one_eq (s : State) (x need : Nat) (t : Cert) :
    checkOne s x need t = verifyT 6 (advance s x) need t := by
  cases t
  rw [checkOne,verifyT]
  simp only [pair_eq]

def verify7 (s : State) (need : Nat) : Cert → Bool
  | .node ks =>
    (s.triples &&& fastGE ((need+6)/7) == maskSet (ks.map Prod.fst)) &&
      ks.all (fun e => checkOne s e.1 (need - pc 14 e.1) e.2)

theorem verify7_eq (s : State) (need : Nat) (t : Cert) :
    verify7 s need t = verifyT 7 s need t := by
  cases t
  rw [verify7,verifyT]
  simp only [one_eq]

def tested7 (U P : List Nat) (need : Nat) (t : Cert) : Bool :=
  (front U == P) && (26 + cost 8 U == need) && verify7 (start P) need t

theorem tested7_eq (U P : List Nat) (need : Nat) (t : Cert) :
    tested7 U P need t = Quick74.tested U P need t := by
  rw [tested7,Quick74.tested,verify7_eq]

theorem sound (U P : List Nat) (need : Nat) (t : Cert)
    (v : tested7 U P need t = true) : Phase72.fastFinish U = false :=
  Quick74.sound U P need t ((tested7_eq U P need t).symm.trans v)
end Common74
#print axioms Common74.tested7_eq
#print axioms Common74.sound
