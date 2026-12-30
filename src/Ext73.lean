module
public import Band73
public import Runner
@[expose] public section


namespace Review73
open Phase72 Z15Review71

def atLeast (d : Nat) := band 14 16383 d true
def lessThan (d : Nat) := band 14 16383 d false
def belowFour (s : Nat) := band 14 s 4 false
def orderFilter (m : Nat) :=
  let w := pc 14 m
  lessThan w ||| ((lessThan (w+1) >>> m) <<< m)

def initial (P : List Nat) :=
  foldTriples (fun a b c => belowFour (a &&& b &&& c)) P (atLeast 9)
def next (P : List Nat) (m pool : Nat) :=
  foldPairs (fun a b => belowFour (a &&& b &&& m)) P (pool &&& orderFilter m)

def checkExt : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, need => decide (need = 0)
  | n+1, P, pool, need =>
    anyBits (fun m => checkExt n (P ++ [m]) (next P m pool) (need - pc 14 m))
      (pool &&& atLeast ((need + n) / (n+1)))

def closeTest (U : List Nat) := checkExt 7 (front U) (initial (front U)) (26 + cost 8 U)

end Review73
