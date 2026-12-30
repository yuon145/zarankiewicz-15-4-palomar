module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data06 : List (Nat × List Nat) := [
  (2, [13, 70, 120, 166, 216, 298, 308, 337, 389, 530, 545, 705, 840, 898]),
  (2, [14, 35, 120, 177, 198, 329, 338, 389, 408, 532, 577, 680, 804, 898])]
theorem check06 : (data06.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
