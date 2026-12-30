module
public import QuickBands
@[expose] public section

namespace Quick74
open Phase72 Review73 Z15Review71

def orderQ (m : Nat) : Nat :=
  let w := pc 14 m
  fastLT w ||| ((fastLT (w+1) >>> m) <<< m)
theorem orderQ_eq (m : Nat) : orderQ m = orderFilter m := by
  simp only [orderQ,fastLT_spec,orderFilter]

def zeroAxis (n : Nat) := band 14 (1 <<< n) 1 false
def projectAxis (n B : Nat) : Nat :=
  let lo := B &&& zeroAxis n
  lo ||| (lo <<< (1 <<< n))
def projectN (x B : Nat) : Nat → Nat
  | 0 => B
  | n+1 =>
    let lo := projectN x B n
    if x.testBit n then lo else projectAxis n lo
def project (x B : Nat) : Nat := projectN x B 14
def all14 : Nat := (1 <<< 16384) - 1

structure State where
  singles : Nat
  pairs : Nat
  triples : Nat
def seed : State := ⟨all14,all14,fastGE 9⟩
def insert (s : State) (x : Nat) : State :=
  ⟨s.singles &&& project x (fastLT 4), s.pairs &&& project x s.singles,
    s.triples &&& project x s.pairs⟩
def start (P : List Nat) : State := P.foldl insert seed
def advance (s : State) (x : Nat) : State :=
  let r := insert s x
  {r with triples := r.triples &&& orderQ x}

def verifyT : Nat → State → Nat → Cert → Bool
  | 0, _, need, _ => decide (need ≠ 0)
  | n+1, s, need, .node ks =>
    (s.triples &&& fastGE ((need+n)/(n+1)) == maskSet (ks.map Prod.fst)) &&
      ks.all (fun e => verifyT n (advance s e.1) (need - pc 14 e.1) e.2)
def tested (U P : List Nat) (need : Nat) (t : Cert) : Bool :=
  (front U == P) && (26 + cost 8 U == need) && verifyT 7 (start P) need t
end Quick74
