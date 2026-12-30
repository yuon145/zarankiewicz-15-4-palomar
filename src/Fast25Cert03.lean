module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word03 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 100, 138, 140, 176, 194, 196]
def tree03 : Cert := .node [(8054,.node []),(8060,.node []),(8109,.node []),(8166,.node [(12249,.node [])]),(8172,.node []),(12025,.node []),(12028,.node []),(12190,.node []),(12249,.node []),(12252,.node [])]
theorem cert03 : Quick74.tested word03 [16304, 11630, 6877, 14771, 14155, 14023, 3647, 511] 66 tree03 = true := by decide +kernel
end Review73
#print axioms Review73.cert03
