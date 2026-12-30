module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word27 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 84, 145, 162, 164, 168, 196]
def tree27 : Cert := .node [(12030,.node []),(3838,.node []),(4030,.node []),(7926,.node [(12237,.node [])]),(8118,.node [(12141,.node [])]),(9982,.node []),(11006,.node []),(11518,.node []),(11710,.node []),(11902,.node [(15289,.node [])]),(11966,.node []),(11998,.node []),(12014,.node [(15289,.node [])]),(12022,.node []),(12026,.node []),(12028,.node []),(12141,.node [(13758,.node [])]),(12156,.node []),(12220,.node []),(12237,.node [(13566,.node []),(14074,.node [])]),(12252,.node []),(13566,.node []),(13758,.node []),(14070,.node []),(14074,.node []),(15289,.node []),(15798,.node []),(15804,.node []),(16054,.node []),(16308,.node []),(16312,.node [])]
theorem cert27 : Quick74.tested word27 [15856, 15182, 5821, 12179, 15467, 9191, 7711, 511] 66 tree27 = true := by decide +kernel
end Review73
#print axioms Review73.cert27
