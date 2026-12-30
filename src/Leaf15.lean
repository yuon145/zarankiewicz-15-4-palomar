module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data15 : List (Nat × List Nat) := [
  (2, [37, 85, 147, 170, 204, 262, 280, 376, 449, 521, 562, 578, 660, 928]),
  (2, [74, 101, 133, 156, 170, 294, 297, 337, 402, 515, 560, 720, 836, 904])]
theorem check15 : (data15.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
