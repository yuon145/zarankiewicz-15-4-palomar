module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word00 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 84, 138, 140, 162, 196, 224]
def tree00 : Cert := .node [(7932,.node []),(8053,.node []),(8060,.node []),(8094,.node []),(8156,.node []),(8172,.node []),(12149,.node [(14238,.node [])]),(12154,.node []),(12156,.node []),(12266,.node []),(12268,.node []),(14073,.node []),(14076,.node []),(14238,.node []),(14297,.node []),(14300,.node []),(15989,.node []),(15996,.node []),(16108,.node []),(16158,.node []),(16213,.node []),(16220,.node []),(16270,.node []),(16332,.node [])]
theorem cert00 : Quick74.tested word00 [16304, 13678, 10973, 14771, 15947, 6087, 3647, 511] 66 tree00 = true := by decide +kernel
end Review73
#print axioms Review73.cert00
