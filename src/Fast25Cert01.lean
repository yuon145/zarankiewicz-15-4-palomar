module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word01 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 84, 138, 162, 164, 196, 200]
def tree01 : Cert := .node [(16286,.node []),(16348,.node []),(7902,.node []),(8094,.node []),(8154,.node []),(8156,.node []),(11998,.node []),(12190,.node []),(12250,.node []),(12252,.node []),(12266,.node []),(12268,.node []),(14076,.node []),(14204,.node []),(14238,.node []),(14300,.node []),(14316,.node []),(15100,.node []),(15262,.node []),(15324,.node []),(15774,.node []),(15833,.node []),(15836,.node []),(16030,.node []),(16092,.node []),(16108,.node []),(16158,.node []),(16220,.node []),(16270,.node []),(16277,.node []),(16278,.node []),(16282,.node []),(16284,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert01 : Quick74.tested word01 [16304, 14702, 9949, 7603, 15947, 13255, 3647, 511] 66 tree01 = true := by decide +kernel
end Review73
#print axioms Review73.cert01
