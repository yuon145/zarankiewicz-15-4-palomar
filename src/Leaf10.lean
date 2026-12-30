module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data10 : List (Nat × List Nat) := [
  (2, [19, 37, 76, 138, 240, 354, 404, 449, 554, 600, 645, 774, 777, 816]),
  (2, [19, 44, 88, 161, 198, 262, 353, 408, 581, 610, 650, 660, 777, 824])]
theorem check10 : (data10.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
