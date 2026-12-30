module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word05 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 100, 138, 148, 168, 194, 196]
def tree05 : Cert := .node [(7902,.node []),(7926,.node []),(7930,.node []),(7932,.node []),(8054,.node []),(8060,.node []),(8087,.node []),(8094,.node []),(8103,.node [(12252,.node [])]),(8150,.node []),(8156,.node []),(8166,.node []),(8172,.node [(12119,.node []),(12183,.node []),(12243,.node [])]),(11998,.node []),(12022,.node []),(12026,.node []),(12028,.node []),(12119,.node []),(12183,.node []),(12190,.node []),(12243,.node []),(12246,.node []),(12252,.node []),(15070,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(15222,.node []),(15228,.node []),(15262,.node []),(15318,.node []),(15324,.node []),(15334,.node []),(15340,.node []),(15966,.node []),(15990,.node []),(15994,.node []),(15996,.node []),(16158,.node []),(16214,.node []),(16220,.node [])]
theorem cert05 : Quick74.tested word05 [16304, 11630, 6877, 13747, 15179, 14023, 3647, 511] 66 tree05 = true := by decide +kernel
end Review73
#print axioms Review73.cert05
