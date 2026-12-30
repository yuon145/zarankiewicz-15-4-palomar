module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data22 : List (Nat × List Nat) := [
  (3, [21, 38, 74, 137, 240, 297, 344, 390, 527, 609, 658, 708, 771, 816]),
  (3, [22, 42, 69, 137, 305, 330, 420, 464, 549, 600, 654, 688, 706, 771])]
theorem check22 : (data22.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
