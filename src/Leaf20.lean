module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data20 : List (Nat × List Nat) := [
  (3, [11, 38, 113, 145, 230, 325, 338, 396, 532, 584, 680, 793, 801, 898]),
  (3, [19, 42, 76, 133, 240, 340, 353, 418, 564, 579, 654, 664, 774, 777])]
theorem check20 : (data20.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
