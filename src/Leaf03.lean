module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data03 : List (Nat × List Nat) := [
  (2, [7, 74, 120, 145, 228, 289, 340, 394, 564, 649, 674, 780, 786, 833]),
  (2, [7, 82, 108, 137, 178, 289, 344, 452, 554, 564, 657, 780, 833, 898])]
theorem check03 : (data03.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
