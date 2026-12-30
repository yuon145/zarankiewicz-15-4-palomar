module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data02 : List (Nat × List Nat) := [
  (2, [7, 73, 146, 172, 240, 289, 340, 394, 554, 564, 593, 780, 834, 897]),
  (2, [7, 74, 120, 145, 172, 289, 340, 450, 564, 649, 674, 780, 786, 833])]
theorem check02 : (data02.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
