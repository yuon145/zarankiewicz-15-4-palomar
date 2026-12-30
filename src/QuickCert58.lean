module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word58 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 112, 138, 152, 176, 193, 196]
def tree58 : Cert := .node [(6142,.node []),(7166,.node []),(14332,.node []),(2046,.node []),(3070,.node []),(5118,.node []),(5630,.node []),(5886,.node []),(6014,.node [(15773,.node [])]),(6078,.node []),(6110,.node []),(6126,.node []),(6134,.node []),(6138,.node []),(6140,.node []),(6654,.node []),(6910,.node [(7669,.node []),(15773,.node [])]),(7031,.node [(14076,.node []),(14268,.node []),(14300,.node []),(15612,.node []),(16108,.node [])]),(7038,.node []),(7102,.node []),(7134,.node []),(7150,.node []),(7158,.node [(15612,.node [])]),(7162,.node []),(7164,.node []),(7645,.node [(14142,.node [])]),(7646,.node []),(7669,.node [(14142,.node []),(15100,.node [])]),(7673,.node []),(7676,.node []),(8142,.node [(10233,.node [])]),(8172,.node []),(9726,.node []),(10174,.node []),(10233,.node [(15710,.node [])]),(10236,.node []),(11229,.node [(14142,.node [])]),(11741,.node [(14142,.node []),(16108,.node [])]),(11742,.node [(16108,.node [])]),(13308,.node []),(13694,.node []),(13820,.node []),(14076,.node []),(14142,.node []),(14204,.node []),(14268,.node []),(14300,.node []),(14316,.node []),(14324,.node []),(14328,.node []),(15100,.node []),(15324,.node []),(15612,.node []),(15710,.node []),(15773,.node []),(15836,.node []),(16108,.node []),(16332,.node [])]
theorem cert58 : tested word58 [12146, 15786, 8085, 14701, 13019, 14023, 3647, 511] 66 tree58 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert58
