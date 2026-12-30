module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word11 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 140, 146, 164, 193, 224]
def tree11 : Cert := .node [(6140,.node []),(7161,.node []),(7164,.node []),(7646,.node [(14073,.node [])]),(7917,.node []),(8156,.node []),(8172,.node []),(13305,.node []),(13308,.node []),(14061,.node []),(14069,.node [(15228,.node [])]),(14073,.node []),(14076,.node []),(14316,.node []),(14841,.node []),(14844,.node []),(15225,.node []),(15228,.node []),(15597,.node []),(15852,.node []),(15981,.node []),(16236,.node [])]
theorem cert11 : Quick74.tested word11 [12272, 15022, 13661, 15667, 15051, 6087, 3647, 511] 66 tree11 = true := by decide +kernel
end Review73
#print axioms Review73.cert11
