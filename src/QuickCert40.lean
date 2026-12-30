module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word40 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 84, 137, 168, 176, 194, 208]
def tree40 : Cert := .node [(7166,.node []),(8188,.node []),(15102,.node []),(16124,.node []),(3070,.node []),(4092,.node []),(5118,.node []),(5630,.node []),(6134,.node []),(6140,.node []),(6654,.node [(16284,.node [])]),(6910,.node []),(7038,.node []),(7102,.node [(15609,.node [])]),(7134,.node []),(7150,.node []),(7158,.node []),(7162,.node []),(7164,.node [(15774,.node [])]),(7646,.node [(16108,.node [])]),(7673,.node [(12246,.node []),(15038,.node []),(15262,.node [])]),(7676,.node [(15262,.node [])]),(7932,.node []),(8060,.node []),(8124,.node []),(8150,.node []),(8156,.node []),(8172,.node [(15582,.node []),(15774,.node [])]),(8180,.node []),(8184,.node []),(9214,.node []),(9726,.node [(16116,.node []),(16284,.node [])]),(10230,.node [(15609,.node []),(15612,.node [])]),(10236,.node [(15774,.node [])]),(11006,.node []),(11230,.node []),(11742,.node [(14268,.node [])]),(12028,.node []),(12246,.node []),(12252,.node [(13758,.node [])]),(13054,.node []),(13246,.node [(15609,.node [])]),(13566,.node []),(13758,.node []),(14070,.node []),(14076,.node []),(14262,.node []),(14268,.node []),(14590,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15086,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(15262,.node []),(15582,.node []),(15609,.node []),(15612,.node []),(15774,.node []),(15996,.node []),(16060,.node []),(16086,.node []),(16092,.node []),(16108,.node []),(16116,.node []),(16120,.node []),(16278,.node []),(16284,.node [])]
theorem cert40 : tested word40 [15730, 12202, 16021, 14701, 5851, 13255, 3647, 511] 66 tree40 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert40
