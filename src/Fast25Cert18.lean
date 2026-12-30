module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word18 : List Nat := [3, 5, 25, 41, 50, 52, 74, 81, 98, 140, 152, 164, 194, 196]
def tree18 : Cert := .node [(6138,.node []),(6140,.node []),(7158,.node [(14253,.node [])]),(7164,.node []),(7646,.node []),(7670,.node []),(7674,.node [(14253,.node [])]),(7676,.node []),(8156,.node []),(10234,.node []),(10236,.node []),(11254,.node []),(11260,.node []),(11742,.node []),(11766,.node []),(11770,.node [(14253,.node [])]),(11772,.node []),(12252,.node []),(13790,.node []),(13814,.node []),(13818,.node []),(13820,.node []),(14253,.node [(15610,.node [])]),(14266,.node []),(14268,.node []),(15582,.node []),(15606,.node []),(15609,.node []),(15610,.node []),(15612,.node [])]
theorem cert18 : Quick74.tested word18 [16240, 11950, 5597, 14771, 15179, 14023, 3647, 511] 66 tree18 = true := by decide +kernel
end Review73
#print axioms Review73.cert18
