module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word31 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 100, 140, 145, 164, 176, 194]
def tree31 : Cert := .node [(11518,.node [(15159,.node [])]),(11710,.node []),(11766,.node []),(11772,.node []),(12220,.node []),(15159,.node [])]
theorem cert31 : Quick74.tested word31 [15344, 8014, 13501, 15763, 11115, 9959, 7711, 511] 66 tree31 = true := by decide +kernel
end Review73
#print axioms Review73.cert31
