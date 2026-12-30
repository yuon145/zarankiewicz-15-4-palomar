module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word02 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 84, 138, 152, 161, 208, 224]
def tree02 : Cert := .node [(3838,.node []),(4030,.node []),(4062,.node []),(4086,.node []),(6910,.node [(15773,.node [])]),(7102,.node [(15605,.node [])]),(7134,.node [(15479,.node []),(15543,.node []),(15605,.node [])]),(7158,.node [(15773,.node [])]),(7422,.node [(15247,.node [])]),(7806,.node []),(11703,.node []),(11710,.node []),(11766,.node []),(12094,.node []),(12150,.node [(15247,.node [])]),(12203,.node []),(12206,.node [(15605,.node [])]),(12262,.node [(15773,.node [])]),(13566,.node [(15247,.node [])]),(13950,.node [(15247,.node [])]),(15247,.node []),(15479,.node []),(15543,.node []),(15550,.node []),(15605,.node []),(15606,.node []),(15773,.node []),(15934,.node []),(15990,.node [])]
theorem cert02 : tested word02 [14258, 15722, 16021, 14701, 10971, 6087, 3647, 511] 66 tree02 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert02
