module
public import ChooseMasks
public import ClearBits
@[expose] public section

/-! A finite calculation on column masks, kept separate from matrix
semantics. Mask bits are indexed by row. Input D lists ZERO masks by row. -/
namespace MasksTail
open ClearBits ChooseMasks
def ok (x : Nat) : Bool := clear (clear (clear x)) == 0
def addDigits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * addDigits bs

def columns (D : List Nat) : List Nat :=
  (List.range 10).map (fun j => addDigits (D.map fun x => !x.testBit j))
def low (C : List Nat) : Nat := addDigits (C.map fun x => pop x == 8)
def mandatory (D : List Nat) : Nat :=
  let L := low (columns D)
  addDigits (D.map fun d =>
    let u := pop L - pop (L &&& d)
    (u == 2) || (u == 0 && decide (5 ≤ pop d)))
def pairs : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map fun y => x &&& y) ++ pairs xs
def triples : List Nat → List Nat
  | [] => []
  | x :: xs => ((pairs xs).map fun y => x &&& y) ++ triples xs

def tests (F : List Nat) (x : Nat) := F.all (fun y => ok (x &&& y))
def pool (C : List Nat) : List Nat :=
  let T := (triples C).filter fun y => !ok y
  (masks 14 10).filter (tests T)
def two (P : List Nat) (x y : Nat) : Bool := tests P (x &&& y)
def more (C P V : List Nat) (x y : Nat) : Bool :=
  V.any fun z => two P x z && two P y z && tests C (x &&& y &&& z)

def accepts (k : Nat) (D : List Nat) : Bool :=
  let C := columns D
  if k == 3 then tests (triples C) (mandatory D)
  else
    let V := pool C
    let P := pairs C
    if k == 0 then !V.isEmpty
    else V.any fun x => V.any fun y => two P x y && (k == 1 || more C P V x y)
end MasksTail
