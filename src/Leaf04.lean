module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data04 : List (Nat × List Nat) := [
  (2, [7, 82, 108, 137, 226, 289, 344, 404, 554, 564, 657, 780, 833, 898]),
  (2, [7, 92, 98, 137, 240, 273, 298, 452, 538, 564, 673, 780, 833, 898])]
theorem check04 : (data04.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
