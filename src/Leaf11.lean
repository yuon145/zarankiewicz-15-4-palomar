module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data11 : List (Nat × List Nat) := [
  (2, [19, 44, 112, 134, 201, 265, 326, 440, 581, 586, 664, 673, 788, 802]),
  (2, [19, 92, 99, 170, 197, 262, 312, 417, 456, 521, 548, 660, 706, 848])]
theorem check11 : (data11.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
