module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data23 : List (Nat × List Nat) := [
  (3, [25, 38, 74, 133, 240, 325, 368, 394, 527, 609, 658, 680, 771, 788]),
  (3, [26, 37, 98, 148, 201, 265, 340, 418, 566, 588, 593, 643, 774, 936])]
theorem check23 : (data23.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
