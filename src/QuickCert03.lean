module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word03 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 84, 152, 161, 168, 194, 208]
def tree03 : Cert := .node [(5886,.node []),(6071,.node []),(6078,.node []),(6110,.node []),(6134,.node []),(9982,.node []),(11766,.node []),(12028,.node []),(12220,.node []),(12252,.node []),(12276,.node []),(13566,.node []),(13758,.node []),(13790,.node []),(13814,.node []),(13950,.node []),(15734,.node []),(15846,.node []),(15996,.node []),(16188,.node []),(16220,.node []),(16244,.node [])]
theorem cert03 : tested word03 [15282, 12138, 16021, 13677, 7387, 13255, 3647, 511] 66 tree03 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert03
