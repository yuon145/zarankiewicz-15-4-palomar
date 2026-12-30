module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word17 : List Nat := [3, 5, 25, 41, 50, 52, 74, 81, 98, 140, 148, 168, 194, 196]
def tree17 : Cert := .node [(6138,.node [(15277,.node []),(16269,.node [])]),(6140,.node []),(10236,.node []),(11254,.node [(15609,.node []),(15789,.node [])]),(11260,.node []),(11772,.node []),(12252,.node []),(13820,.node []),(14253,.node []),(14268,.node []),(15277,.node []),(15286,.node []),(15292,.node []),(15609,.node []),(15612,.node []),(15789,.node []),(15804,.node []),(16269,.node []),(16284,.node [])]
theorem cert17 : Quick74.tested word17 [16240, 11950, 6621, 13747, 15179, 14023, 3647, 511] 66 tree17 = true := by decide +kernel
end Review73
#print axioms Review73.cert17
