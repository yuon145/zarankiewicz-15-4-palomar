module
public import TopData8
@[expose] public section

namespace EightB

def start8 (P : List Nat) (D : Nat) : Prop :=
  ∀ m : Fin 1024, pc m.val = 4 →
    (∀ x ∈ P, 5 ≤ pc (x ||| m.val)) →
    P.Pairwise (fun x y => 7 ≤ pc (x ||| y ||| m.val)) →
    D.testBit m.val = true

set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

end EightB
