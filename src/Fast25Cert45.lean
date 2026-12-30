module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word45 : List Nat := [3, 5, 25, 41, 50, 74, 82, 100, 104, 140, 146, 148, 164, 193]
def tree45 : Cert := .node [(9982,.node []),(10167,.node [(15100,.node [])]),(11003,.node [(15852,.node [])]),(11518,.node []),(12026,.node []),(12028,.node []),(12213,.node []),(12220,.node []),(12252,.node [(14135,.node [])]),(12268,.node []),(14076,.node []),(14135,.node [(15100,.node [])]),(15097,.node [(15726,.node [])]),(15100,.node []),(15726,.node []),(15852,.node []),(16045,.node []),(16108,.node []),(16236,.node [])]
theorem cert45 : Quick74.tested word45 [8176, 15246, 9597, 15571, 13227, 11879, 7711, 511] 66 tree45 = true := by decide +kernel
end Review73
#print axioms Review73.cert45
