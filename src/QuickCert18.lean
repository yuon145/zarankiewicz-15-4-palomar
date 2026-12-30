module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word18 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 137, 152, 176, 194, 196]
def tree18 : Cert := .node [(8158,.node []),(16124,.node []),(16348,.node []),(4062,.node []),(5886,.node []),(6078,.node []),(6110,.node []),(6134,.node [(12025,.node [])]),(6910,.node []),(7031,.node [(11742,.node []),(14076,.node []),(14268,.node []),(14300,.node []),(15612,.node []),(16108,.node []),(16120,.node [])]),(7102,.node []),(7134,.node []),(7158,.node [(12025,.node [])]),(7645,.node []),(7646,.node []),(7669,.node []),(7902,.node []),(7932,.node []),(8030,.node []),(8094,.node []),(8124,.node []),(8142,.node []),(8150,.node []),(8154,.node []),(8156,.node []),(8180,.node []),(10174,.node []),(11229,.node [(14142,.node [])]),(11741,.node [(14142,.node [])]),(11742,.node []),(12025,.node []),(12028,.node []),(12190,.node []),(12249,.node [(14142,.node [])]),(12252,.node []),(14076,.node []),(14142,.node [(15324,.node [])]),(14268,.node []),(14300,.node []),(14324,.node []),(15100,.node []),(15324,.node []),(15612,.node []),(15710,.node []),(15773,.node []),(15836,.node []),(15996,.node []),(16060,.node []),(16092,.node []),(16108,.node []),(16116,.node []),(16120,.node []),(16158,.node []),(16220,.node []),(16284,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert18 : tested word18 [15794, 12138, 8085, 14701, 13019, 14023, 3647, 511] 66 tree18 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert18
