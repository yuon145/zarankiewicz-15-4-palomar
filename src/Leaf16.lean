module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data16 : List (Nat × List Nat) := [
  (2, [74, 101, 133, 156, 170, 297, 326, 337, 402, 515, 560, 720, 804, 904]),
  (3, [7, 25, 105, 164, 212, 306, 322, 408, 554, 588, 658, 705, 801, 902])]
theorem check16 : (data16.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
