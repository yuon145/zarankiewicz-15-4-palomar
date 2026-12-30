module
public import Table8
@[expose] public section


/-!
A color consists of a six-element set of columns and an earlier row
whose holes lie in that set.  No two further rows can both be contained in it.
Covers may overlap. A greedy choice, deleting just one color per row, suffices.
-/
namespace EightB

def paint8 (W : List Nat) (D : Nat) : List (Nat × Nat) → Bool
  | [] => D == 0
  | (b,z) :: rest =>
    (decide (b < 1024) && (pc b == 6) && decide (z ∈ W) && ((b ||| z) == b)) &&
    paint8 W (D &&& ok7 b) rest

end EightB
