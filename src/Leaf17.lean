module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data17 : List (Nat × List Nat) := [
  (3, [7, 49, 90, 108, 193, 266, 404, 424, 596, 610, 652, 658, 801, 899]),
  (3, [7, 49, 90, 193, 266, 356, 404, 424, 553, 596, 610, 652, 658, 899])]
theorem check17 : (data17.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
