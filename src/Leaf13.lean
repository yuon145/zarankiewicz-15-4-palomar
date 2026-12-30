module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data13 : List (Nat × List Nat) := [
  (2, [21, 42, 97, 146, 204, 268, 338, 417, 582, 600, 649, 676, 771, 824]),
  (2, [21, 90, 101, 172, 198, 262, 360, 408, 417, 521, 546, 658, 705, 848])]
theorem check13 : (data13.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
