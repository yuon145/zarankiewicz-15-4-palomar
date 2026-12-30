module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word04 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 88, 133, 152, 176, 194, 224]
def tree04 : Cert := .node [(2046,.node [(12021,.node [])]),(4062,.node [(15159,.node [])]),(5118,.node [(12021,.node [])]),(5886,.node [(12021,.node [])]),(6014,.node [(12021,.node [])]),(6654,.node [(12021,.node []),(16015,.node [])]),(7134,.node [(12021,.node []),(14135,.node [])]),(7158,.node []),(7902,.node [(11127,.node []),(13687,.node []),(14711,.node []),(15159,.node [])]),(8030,.node []),(9726,.node [(16015,.node [])]),(10103,.node []),(10174,.node []),(10230,.node []),(10750,.node [(16015,.node [])]),(11127,.node []),(11254,.node [(16015,.node [])]),(12021,.node [(13694,.node []),(14142,.node [])]),(13687,.node []),(13694,.node [(16015,.node [])]),(14135,.node []),(14142,.node []),(14198,.node []),(14711,.node []),(14718,.node []),(14830,.node []),(15159,.node []),(15222,.node []),(15334,.node []),(16015,.node [])]
theorem cert04 : tested word04 [15794, 12138, 15765, 14957, 13019, 6087, 3647, 511] 66 tree04 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert04
