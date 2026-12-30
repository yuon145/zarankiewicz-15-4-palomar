module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data07 : List (Nat × List Nat) := [
  (2, [14, 54, 105, 161, 198, 281, 325, 354, 402, 515, 592, 664, 808, 900]),
  (2, [14, 54, 105, 161, 198, 281, 354, 389, 402, 515, 592, 664, 808, 836])]
theorem check07 : (data07.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
