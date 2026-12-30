module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data09 : List (Nat × List Nat) := [
  (2, [19, 37, 76, 138, 240, 298, 344, 389, 568, 610, 660, 705, 774, 777]),
  (2, [19, 37, 76, 138, 240, 298, 404, 449, 600, 610, 645, 774, 777, 816])]
theorem check09 : (data09.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
