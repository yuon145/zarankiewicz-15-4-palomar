module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data19 : List (Nat × List Nat) := [
  (3, [11, 37, 120, 149, 226, 337, 354, 408, 530, 580, 652, 775, 808, 897]),
  (3, [11, 37, 184, 197, 216, 306, 332, 337, 532, 578, 674, 775, 808, 897])]
theorem check19 : (data19.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
