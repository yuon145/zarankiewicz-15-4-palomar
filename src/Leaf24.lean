module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data24 : List (Nat × List Nat) := [
  (3, [26, 38, 69, 137, 240, 330, 404, 417, 527, 561, 616, 706, 771, 788]),
  (3, [28, 35, 112, 133, 202, 266, 325, 436, 570, 582, 585, 658, 785, 928])]
theorem check24 : (data24.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
