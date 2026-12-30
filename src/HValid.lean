module
public import NineInside
@[expose] public section


/-!
Residual 14 × 14 rectangle for a pivot of degree fourteen or fifteen.
Each encoded mask has a set bit in exactly those positions where the
projected row has a zero. The residual lower bound suffices without column bounds.
-/
namespace High
open Z15 Deletion

structure Block (M : Mat) (R C : List I) : Prop where
  nr : R.Nodup
  nc : C.Nodup
  lr : R.length = 14
  lc : C.length = 14
  wt : ∀ i ∈ R, 8 ≤ row M C i
  pair : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → meet M C i j ≤ 6
  triple : ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, i ≠ j → i ≠ k → j ≠ k →
    meet M (C.filter (M i)) j k ≤ 3
  sum : 118 ≤ total R (row M C)

def pc (m : Nat) := ClearBits.pop m
def cost (W : List Nat) := (W.map pc).sum

structure Valid (W : List Nat) : Prop where
  len : W.length = 14
  bd : ∀ m ∈ W, m < 16384
  wt : ∀ m ∈ W, pc m ≤ 6
  pair : ∀ x y, [x,y].Sublist W → 8 ≤ pc (x ||| y)
  triple : ∀ x y z, [x,y,z].Sublist W → 11 ≤ pc (x ||| y ||| z)
  sum : cost W ≤ 78

end High
