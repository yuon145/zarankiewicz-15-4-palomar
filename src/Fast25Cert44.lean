module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word44 : List Nat := [3, 5, 25, 41, 50, 74, 82, 100, 104, 140, 146, 148, 161, 196]
def tree44 : Cert := .node [(7422,.node []),(7932,.node []),(8124,.node [(9979,.node []),(11003,.node [])]),(8141,.node [(9979,.node []),(9982,.node []),(11003,.node [])]),(8156,.node []),(8172,.node []),(9979,.node [(15678,.node [])]),(9982,.node []),(11003,.node [(15678,.node [])]),(14076,.node []),(15097,.node [(15678,.node [])]),(15100,.node []),(15678,.node []),(15804,.node []),(16045,.node []),(16060,.node []),(16188,.node [])]
theorem cert44 : Quick74.tested word44 [12272, 15246, 5501, 15571, 13227, 11879, 7711, 511] 66 tree44 = true := by decide +kernel
end Review73
#print axioms Review73.cert44
