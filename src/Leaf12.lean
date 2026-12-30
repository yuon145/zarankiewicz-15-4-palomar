module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data12 : List (Nat × List Nat) := [
  (2, [19, 92, 99, 170, 197, 262, 360, 408, 417, 521, 548, 660, 706, 848]),
  (2, [19, 99, 156, 170, 197, 262, 344, 360, 417, 521, 548, 596, 706, 912])]
theorem check12 : (data12.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
