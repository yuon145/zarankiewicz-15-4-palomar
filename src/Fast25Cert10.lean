module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word10 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 140, 145, 164, 194, 224]
def tree10 : Cert := .node [(4089,.node [(15582,.node []),(15822,.node [])]),(4092,.node []),(7646,.node [(15993,.node [])]),(7676,.node []),(8060,.node []),(8124,.node []),(10233,.node [(15582,.node []),(15822,.node [])]),(10234,.node [(15597,.node []),(15989,.node [])]),(10236,.node []),(11742,.node [(15989,.node []),(15993,.node [])]),(11769,.node []),(11772,.node []),(12153,.node [(15582,.node []),(15822,.node [])]),(12156,.node []),(15582,.node []),(15597,.node []),(15605,.node []),(15609,.node []),(15612,.node []),(15822,.node []),(15852,.node []),(15981,.node []),(15989,.node []),(15993,.node []),(15996,.node []),(16236,.node [])]
theorem cert10 : Quick74.tested word10 [15344, 11950, 13661, 15667, 15051, 6087, 3647, 511] 66 tree10 = true := by decide +kernel
end Review73
#print axioms Review73.cert10
