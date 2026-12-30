module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word61 : List Nat := [3, 12, 19, 37, 42, 52, 70, 84, 97, 138, 152, 176, 193, 200]
def tree61 : Cert := .node [(5886,.node [(15703,.node []),(15733,.node []),(15773,.node []),(15797,.node [])]),(6014,.node [(15609,.node []),(15773,.node []),(15797,.node []),(15857,.node [])]),(6110,.node [(11191,.node []),(14775,.node []),(15609,.node []),(15733,.node []),(15797,.node []),(15857,.node [])]),(6131,.node [(15740,.node []),(15836,.node []),(16236,.node [])]),(6134,.node [(15773,.node [])]),(6910,.node [(15703,.node []),(15733,.node [])]),(7031,.node [(14076,.node []),(15609,.node []),(15612,.node []),(16108,.node [])]),(7038,.node []),(7095,.node [(14076,.node [])]),(7134,.node []),(7155,.node []),(7158,.node []),(7646,.node [(11191,.node [])]),(8142,.node [(11191,.node []),(13687,.node [])]),(11191,.node [(14076,.node []),(15710,.node []),(15740,.node []),(15836,.node []),(16236,.node []),(16332,.node [])]),(13687,.node [(15100,.node [])]),(13694,.node [(15609,.node [])]),(14076,.node [(14711,.node []),(14775,.node [])]),(14142,.node [(15609,.node [])]),(14204,.node [(15609,.node [])]),(14300,.node []),(14324,.node []),(14590,.node [(15733,.node [])]),(14711,.node [(15100,.node []),(15612,.node []),(16108,.node [])]),(14718,.node []),(14775,.node []),(14814,.node []),(14835,.node []),(14838,.node []),(15038,.node [(15703,.node []),(15733,.node [])]),(15100,.node [(15703,.node []),(15710,.node []),(15733,.node [])]),(15166,.node []),(15228,.node []),(15262,.node []),(15286,.node []),(15324,.node []),(15348,.node []),(15609,.node []),(15612,.node []),(15703,.node []),(15710,.node []),(15733,.node []),(15740,.node []),(15773,.node []),(15797,.node []),(15836,.node []),(15857,.node []),(15860,.node []),(16108,.node []),(16236,.node []),(16332,.node []),(16356,.node [])]
theorem cert61 : tested word61 [12018, 15786, 16149, 6637, 13147, 14023, 3647, 511] 66 tree61 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert61
