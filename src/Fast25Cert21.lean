module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word21 : List Nat := [3, 5, 25, 41, 50, 52, 74, 81, 104, 140, 146, 164, 194, 196]
def tree21 : Cert := .node [(6134,.node []),(6138,.node []),(7158,.node []),(8023,.node []),(8039,.node [(10234,.node []),(14266,.node [])]),(8150,.node []),(8166,.node []),(10230,.node []),(10234,.node []),(13814,.node []),(13818,.node []),(14262,.node []),(14266,.node []),(14838,.node []),(14842,.node []),(15582,.node []),(15710,.node []),(15830,.node []),(15834,.node []),(15846,.node []),(15850,.node [])]
theorem cert21 : Quick74.tested word21 [16240, 11182, 5597, 15539, 15179, 14023, 3647, 511] 66 tree21 = true := by decide +kernel
end Review73
#print axioms Review73.cert21
