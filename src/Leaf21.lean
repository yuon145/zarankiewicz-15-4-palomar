module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data21 : List (Nat × List Nat) := [
  (3, [19, 44, 73, 134, 240, 284, 291, 464, 596, 610, 673, 716, 773, 778]),
  (3, [19, 44, 74, 133, 240, 340, 353, 418, 562, 581, 654, 664, 774, 777])]
theorem check21 : (data21.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
