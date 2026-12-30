module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word81 : List Nat := [3, 12, 19, 37, 42, 52, 73, 84, 98, 138, 152, 164, 193, 208]
def tree81 : Cert := .node [(6142,.node []),(8188,.node []),(13310,.node []),(2046,.node []),(4092,.node []),(5118,.node []),(5630,.node [(16185,.node []),(16281,.node [])]),(5886,.node [(16281,.node [])]),(6014,.node []),(6078,.node []),(6110,.node []),(6126,.node [(16185,.node []),(16281,.node [])]),(6134,.node []),(6138,.node []),(6140,.node []),(6654,.node []),(7150,.node []),(7164,.node []),(7631,.node [(12156,.node []),(14142,.node [])]),(7646,.node [(14265,.node [])]),(7676,.node []),(7932,.node [(11215,.node [])]),(8060,.node [(11215,.node [])]),(8121,.node []),(8124,.node []),(8142,.node [(14265,.node [])]),(8156,.node []),(8172,.node []),(8180,.node [(11215,.node [])]),(8184,.node [(11215,.node [])]),(9214,.node []),(10110,.node []),(10236,.node []),(11215,.node [(14142,.node []),(16188,.node [])]),(12156,.node []),(12252,.node []),(12798,.node []),(13054,.node []),(13182,.node []),(13246,.node []),(13278,.node []),(13294,.node []),(13302,.node []),(13306,.node []),(13308,.node []),(14142,.node []),(14265,.node []),(14268,.node []),(14718,.node []),(14814,.node []),(15214,.node []),(15228,.node []),(15310,.node []),(15324,.node []),(16185,.node []),(16188,.node []),(16281,.node []),(16284,.node [])]
theorem cert81 : tested word81 [12210, 15594, 14165, 14765, 7003, 14023, 3647, 511] 66 tree81 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert81
