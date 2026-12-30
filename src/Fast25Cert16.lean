module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word16 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 88, 145, 162, 164, 194, 196]
def tree16 : Cert := .node [(6138,.node [(12013,.node [])]),(6140,.node []),(7161,.node [(11998,.node [])]),(7164,.node []),(7902,.node [(11257,.node []),(15225,.node []),(15285,.node []),(15289,.node [])]),(7917,.node [(10234,.node []),(14266,.node [])]),(8030,.node [(12265,.node []),(15289,.node [])]),(8109,.node [(12250,.node []),(14202,.node [])]),(8154,.node [(12205,.node []),(14253,.node []),(15277,.node []),(15285,.node []),(15289,.node []),(15292,.node [])]),(8156,.node [(15289,.node [])]),(8169,.node [(12126,.node [])]),(8172,.node []),(10234,.node []),(10236,.node []),(11257,.node []),(11260,.node []),(11998,.node [(15225,.node [])]),(12013,.node [(14198,.node []),(14202,.node []),(14266,.node [])]),(12126,.node [(15289,.node [])]),(12205,.node [(14202,.node [])]),(12250,.node []),(12252,.node []),(12265,.node [(14174,.node []),(14198,.node []),(14202,.node []),(14204,.node []),(15198,.node [])]),(12268,.node [(14202,.node [])]),(14174,.node [(15289,.node [])]),(14198,.node []),(14202,.node [(15277,.node [])]),(14204,.node []),(14253,.node []),(14266,.node []),(14268,.node []),(15198,.node []),(15225,.node []),(15228,.node []),(15277,.node []),(15285,.node []),(15289,.node []),(15292,.node [])]
theorem cert16 : Quick74.tested word16 [15856, 11182, 5981, 15923, 15563, 13255, 3647, 511] 66 tree16 = true := by decide +kernel
end Review73
#print axioms Review73.cert16
