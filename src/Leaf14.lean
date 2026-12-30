module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data14 : List (Nat × List Nat) := [
  (2, [21, 101, 154, 172, 198, 262, 344, 360, 417, 521, 546, 594, 705, 912]),
  (2, [22, 41, 100, 145, 202, 266, 337, 420, 579, 600, 652, 674, 773, 944])]
theorem check14 : (data14.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
