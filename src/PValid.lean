module
public import NineInside
@[expose] public section


/-! Zero masks in twelve retained columns. A saturated pair uses exactly
six positions together with the pivot. Every remaining row must meet those
positions in three, and their six column totals are fixed. -/
namespace Ten
open Z15 Deletion

def pc (m : Nat) := ClearBits.pop m
abbrev cost := Nine.cost
abbrev holes := Nine.holes
def miss (M : Mat) (C : List I) (i : I) := MasksTail.addDigits (C.map fun j => !(M i j))

structure Valid (W : List Nat) : Prop where
  len : W.length = 14
  bd : ∀ m ∈ W, m < 4096
  wt : ∀ m ∈ W, 2 ≤ pc m ∧ pc m ≤ 6
  pair : ∀ x y, [x,y].Sublist W → 6 ≤ pc (x ||| y)
  triple : ∀ x y z, [x,y,z].Sublist W → 9 ≤ pc (x ||| y ||| z)
  sum : cost W ≤ 67
  cols : ∀ j : Nat, j < 12 → 2 ≤ holes W j ∧ holes W j ≤ 6
  tight : ∀ x y z, [x,y,z].Sublist W →
    (pc (x ||| y) = 6 ∨ pc (x ||| z) = 6 ∨ pc (y ||| z) = 6) → pc (x ||| y ||| z) = 9
  tight_cols : ∀ x y, [x,y].Sublist W → pc (x ||| y) = 6 →
    ∀ j : Nat, j < 12 → (x ||| y).testBit j = false → holes W j = 6

structure Pivot (M : Mat) (a : I) (R C : List I) : Prop where
  reg : Regular M 12 13
  pr : R.Perm (Nine.rest a)
  nc : C.Nodup
  lc : C.length = 12
  occ : ∀ j ∈ C, M a j = true
  heavy : 101 ≤ total R (row M C)

end Ten
