module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data00 : List (Nat × List Nat) := [
  (1, [22, 89, 101, 166, 202, 268, 305, 354, 385, 515, 552, 664, 708, 848]),
  (2, [7, 26, 114, 161, 212, 300, 321, 394, 564, 588, 649, 706, 785, 802])]
theorem check00 : (data00.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
