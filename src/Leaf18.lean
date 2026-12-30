module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data18 : List (Nat × List Nat) := [
  (3, [7, 49, 108, 193, 266, 338, 404, 424, 553, 596, 610, 652, 658, 899]),
  (3, [7, 57, 81, 140, 228, 290, 330, 408, 538, 564, 673, 706, 833, 902])]
theorem check18 : (data18.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
