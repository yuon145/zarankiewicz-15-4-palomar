module
public import GraphCover
@[expose] public section

namespace Review73
open Phase72 Phase73 Z15Review71 DM

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::ins x ys
def isort : List Nat → List Nat
  | [] => []
  | x::xs => ins x (isort xs)

def dOK (v : Nat) := decide (4 ≤ v) && decide (v ≤ 5)
def enter (a : Nat) (B C : List Nat) :=
   let A := [25,41,a]
   let B' := 50 :: B
   let f := sumRows A B' C
   if dOK (f 3) && dOK (f 4) && dOK (f 5) && dOK (f 6) && dOK (f 7)
   then [3::5::isort (A ++ B' ++ C ++ [recover A B' C])]
   else []
def selected (a : Nat) := (selectK (available a 1) 3).flatMap fun B =>
  (selectK (available a 2) 4).flatMap fun C => enter a B C

end Review73
