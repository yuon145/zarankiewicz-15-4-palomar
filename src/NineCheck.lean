module
public import NineBits
public import NineOuter
public import NineInside
@[expose] public section


/-! Compact exterior certificates. A bit with number x represents an actual
14-bit column x. Each cut stores a set of four rows q and three already
present columns in positions i < j < k. It only excludes a future x when
the four rows occur in all three columns, and in x. -/
namespace Nine
open MasksTail TailSuffices
def qset (t : Nat) := t / 4096
def ii (t : Nat) := t / 256 % 16
def jj (t : Nat) := t / 16 % 16
def kk (t : Nat) := t % 16
def cutOK (C : List Nat) (t : Nat) : Bool :=
  let q := qset t
  decide (ii t < jj t) && decide (jj t < kk t) && decide (kk t < C.length) &&
    decide (q < 16384) && !ok q &&
    ((C[ii t]! &&& (C[jj t]! &&& C[kk t]!)) &&& q == q)

inductive Pr where
  | mk (cuts : List Nat) (branches : List (Nat × Pr))

def combine {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | t::ts => f t ||| combine f ts

def ban (cuts : List Nat) := combine (fun t => supers (qset t)) cuts
def offer (kids : List (Nat × Pr)) := combine (fun k => 1 <<< k.1) kids

def prune (C : List Nat) (A : Nat) : List Nat → Pr → Bool
  | [], _ => false
  | k::ks, .mk cuts kids =>
    let P := A ||| ban cuts
    cuts.all (cutOK C) &&
    ((pool k &&& (P ||| offer kids)) == pool k) &&
    kids.all (fun y => prune (y.1::C) P ks y.2)

def checkAt (C : List Nat) (w : List Nat) (p : Pr) : Bool :=
   prune C 0 w p

inductive Plan where
  | lo (a b : Pr)
  | hi (a b c : Pr)

def proveBlock (D : List Nat) (p : Plan) : Bool :=
  let C := columns D
  match p with
  | .lo a b => (cost D == 60) && checkAt C [11,11,10,9] a && checkAt C [11,10,10,10] b
  | .hi a b c => (cost D == 59) && checkAt C [11,11,9,9] a && checkAt C [11,10,10,9] b &&
    checkAt C [10,10,10,10] c
end Nine
