module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word02 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 100, 138, 140, 148, 194, 224]
def tree02 : Cert := .node [(7930,.node []),(7932,.node []),(8060,.node [(15247,.node [])]),(8109,.node []),(8156,.node []),(8172,.node []),(12025,.node [(14310,.node [])]),(12026,.node [(14253,.node []),(15247,.node [])]),(12028,.node [(15247,.node [])]),(12249,.node []),(12252,.node []),(14198,.node []),(14204,.node []),(14253,.node []),(14310,.node []),(14316,.node []),(15247,.node []),(15595,.node []),(15994,.node []),(15996,.node []),(16045,.node []),(16106,.node []),(16108,.node []),(16220,.node []),(16269,.node []),(16332,.node [])]
theorem cert02 : Quick74.tested word02 [16304, 11630, 13021, 14771, 14155, 7879, 3647, 511] 66 tree02 = true := by decide +kernel
end Review73
#print axioms Review73.cert02
