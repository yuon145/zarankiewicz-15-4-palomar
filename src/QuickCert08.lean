module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word08 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 88, 140, 161, 176, 194, 208]
def tree08 : Cert := .node [(5630,.node [(16241,.node []),(16244,.node [])]),(6007,.node [(6140,.node []),(7164,.node []),(8156,.node []),(8180,.node []),(10236,.node []),(11257,.node []),(11260,.node []),(12252,.node []),(12276,.node []),(14076,.node []),(14204,.node []),(15100,.node []),(15228,.node []),(15582,.node []),(16092,.node []),(16116,.node []),(16220,.node []),(16244,.node [])]),(6137,.node [(15734,.node []),(16244,.node [])]),(6140,.node [(15731,.node []),(15734,.node []),(16241,.node []),(16244,.node [])]),(6654,.node []),(7161,.node []),(7164,.node []),(7646,.node []),(7670,.node [(14201,.node []),(14204,.node [])]),(8153,.node []),(8156,.node []),(8177,.node [(13694,.node []),(14204,.node [])]),(8180,.node [(13694,.node []),(14201,.node []),(14204,.node [])]),(9726,.node []),(10233,.node []),(10236,.node []),(10750,.node []),(11257,.node []),(11260,.node []),(11742,.node []),(11766,.node []),(12249,.node []),(12252,.node []),(12273,.node []),(12276,.node []),(13566,.node []),(13694,.node []),(14073,.node []),(14076,.node []),(14201,.node []),(14204,.node []),(14590,.node []),(14718,.node []),(15097,.node []),(15100,.node []),(15225,.node []),(15228,.node []),(15582,.node []),(15606,.node []),(15710,.node []),(15731,.node []),(15734,.node []),(16089,.node []),(16092,.node []),(16113,.node []),(16116,.node []),(16217,.node []),(16220,.node []),(16241,.node []),(16244,.node [])]
theorem cert08 : tested word08 [15282, 12138, 15765, 15469, 5851, 13255, 3647, 511] 66 tree08 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert08
