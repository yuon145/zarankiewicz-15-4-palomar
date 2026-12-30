module
public import MasksTail
@[expose] public section

namespace MasksTail
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def data01 : List (Nat × List Nat) := [
  (2, [7, 52, 74, 172, 225, 281, 298, 340, 385, 593, 674, 708, 780, 786]),
  (2, [7, 60, 90, 113, 147, 290, 332, 394, 521, 612, 673, 706, 784, 900])]
theorem check01 : (data01.all fun t => !(accepts t.1 t.2)) = true := by decide +kernel
end MasksTail
