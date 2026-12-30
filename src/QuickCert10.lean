module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word10 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 88, 148, 161, 168, 194, 208]
def tree10 : Cert := .node [(5118,.node []),(5630,.node [(16244,.node [])]),(6007,.node [(11257,.node []),(11260,.node []),(11772,.node []),(12252,.node []),(15740,.node [])]),(6110,.node [(15225,.node [])]),(6134,.node [(15225,.node []),(15740,.node [])]),(9726,.node []),(10750,.node []),(11257,.node []),(11260,.node []),(11766,.node []),(11772,.node []),(12252,.node []),(12276,.node []),(13054,.node []),(13566,.node []),(13694,.node []),(14046,.node []),(14070,.node []),(14718,.node []),(15225,.node []),(15228,.node []),(15734,.node []),(15740,.node []),(16220,.node []),(16244,.node [])]
theorem cert10 : tested word10 [15282, 12138, 15765, 13933, 7387, 13255, 3647, 511] 66 tree10 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert10
