module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word17 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 137, 152, 164, 194, 208]
def tree17 : Cert := .node [(5886,.node [(16217,.node [])]),(6078,.node []),(6110,.node [(15993,.node [])]),(6134,.node [(12025,.node []),(15993,.node [])]),(7031,.node [(7932,.node []),(8156,.node []),(10206,.node []),(11742,.node []),(12028,.node []),(12252,.node []),(15100,.node []),(15324,.node []),(15996,.node []),(16220,.node [])]),(7158,.node [(12025,.node []),(12028,.node []),(12249,.node []),(15993,.node []),(15996,.node []),(16217,.node []),(16220,.node [])]),(7645,.node [(13950,.node [])]),(7646,.node []),(7669,.node [(9982,.node []),(13054,.node []),(13950,.node [])]),(7932,.node [(14195,.node []),(16211,.node [])]),(8124,.node []),(8150,.node [(12025,.node []),(15993,.node [])]),(8156,.node []),(8180,.node []),(9982,.node []),(10174,.node []),(10206,.node []),(10230,.node []),(11229,.node [(13950,.node []),(14142,.node []),(14195,.node []),(14198,.node [])]),(11741,.node [(13950,.node []),(15094,.node [])]),(11742,.node []),(12025,.node [(13246,.node []),(13302,.node []),(15318,.node [])]),(12028,.node []),(12246,.node []),(12249,.node [(15094,.node [])]),(12252,.node []),(13054,.node [(16217,.node [])]),(13246,.node [(15993,.node [])]),(13278,.node [(15993,.node [])]),(13302,.node [(15993,.node [])]),(13950,.node []),(14142,.node []),(14174,.node []),(14195,.node [(14590,.node []),(15100,.node [])]),(14198,.node []),(14590,.node []),(14814,.node []),(15094,.node [(16217,.node [])]),(15100,.node [(16211,.node [])]),(15318,.node [(15993,.node [])]),(15324,.node []),(15710,.node []),(15993,.node []),(15996,.node []),(16211,.node []),(16214,.node []),(16217,.node []),(16220,.node [])]
theorem cert17 : tested word17 [15794, 12138, 14229, 14701, 6875, 14023, 3647, 511] 66 tree17 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert17
