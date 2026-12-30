module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data08 : List (Nat × List Nat) := [
  (2, [14, 86, 97, 145, 170, 259, 308, 456, 562, 581, 649, 808, 848, 900]),
  (2, [14, 90, 97, 145, 166, 259, 308, 456, 562, 581, 649, 808, 848, 900])]
theorem check08 : (data08.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
