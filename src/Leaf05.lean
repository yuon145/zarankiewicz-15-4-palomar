module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data05 : List (Nat × List Nat) := [
  (2, [11, 70, 120, 166, 216, 300, 306, 337, 389, 532, 545, 705, 840, 898]),
  (2, [13, 35, 120, 209, 228, 275, 325, 390, 408, 532, 578, 680, 778, 804])]
theorem check05 : (data05.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
