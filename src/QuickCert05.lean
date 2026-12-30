module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word05 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 88, 133, 168, 176, 194, 208]
def tree05 : Cert := .node [(5118,.node [(12021,.node [])]),(6654,.node [(12021,.node [])]),(7134,.node [(12021,.node [])]),(7158,.node [(11997,.node [])]),(9214,.node []),(9726,.node []),(10103,.node []),(10230,.node []),(10233,.node []),(10236,.node []),(10750,.node []),(11127,.node []),(11230,.node []),(11254,.node []),(11997,.node [(13694,.node [])]),(12021,.node [(13694,.node [])]),(13054,.node []),(13182,.node []),(13694,.node []),(14198,.node []),(14204,.node []),(14590,.node []),(14718,.node []),(15070,.node []),(15094,.node []),(15198,.node []),(15222,.node [])]
theorem cert05 : tested word05 [15794, 12138, 15765, 14957, 5851, 13255, 3647, 511] 66 tree05 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert05
