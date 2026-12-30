module
public import CloseTail
@[expose] public section


namespace EightB
open Z15 Deletion CloseTail EncodeTail TenPivot
def pc (m : Nat) := ClearBits.pop m
def cost (W : List Nat) := (W.map pc).sum
def holes (W : List Nat) (j : Nat) := (W.filter (fun m => m.testBit j)).length
def lows (W : List Nat) := MasksTail.low (MasksTail.columns W)
def lowRows (W : List Nat) :=
  W.filter (fun m => decide (pc (lows W) - pc (lows W &&& m) ≤ 1))
def lowCond (W : List Nat) : Prop :=
  pc (lows W) = 3 ∧ (lowRows W).length = 4 ∧
  ∀ j : Nat, j < 10 → (holes W j = 6 → 3 ≤ holes (lowRows W) j) ∧
    (holes W j ≠ 6 → holes (lowRows W) j = 1)
structure Valid (W : List Nat) (k : Nat) : Prop where
  len : W.length = 14
  bd : ∀ m ∈ W, m < 1024
  wt : ∀ m ∈ W, 3 ≤ pc m ∧ pc m ≤ 6
  four : 4 ≤ (W.filter (fun m => pc m == 3)).length
  pair : ∀ x y, [x,y].Sublist W → 5 ≤ pc (x ||| y)
  triple : ∀ x y z, [x,y,z].Sublist W → 7 ≤ pc (x ||| y ||| z)
  sum : cost W = 50+k
  cap : k ≤ 3
  cols : ∀ j : Nat, j < 10 → 5 ≤ holes W j ∧ holes W j ≤ 6
  low : k = 3 → lowCond W

def remask (Q : List Nat) (m : Nat) := MasksTail.addDigits (Q.map m.testBit)
end EightB
