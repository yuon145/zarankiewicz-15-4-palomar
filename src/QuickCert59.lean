module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word59 : List Nat := [3, 12, 19, 37, 42, 52, 70, 84, 97, 137, 152, 168, 194, 208]
def tree59 : Cert := .node [(14206,.node []),(16252,.node []),(5886,.node []),(6014,.node []),(6110,.node []),(6131,.node [(12156,.node []),(12252,.node []),(15740,.node []),(15996,.node []),(16060,.node []),(16236,.node [])]),(6134,.node []),(7158,.node []),(7646,.node []),(7932,.node [(14195,.node [])]),(8060,.node []),(8150,.node []),(8156,.node []),(8180,.node []),(10110,.node []),(11254,.node []),(12028,.node [(14195,.node [])]),(12156,.node []),(12252,.node []),(12276,.node []),(13182,.node []),(13694,.node []),(13950,.node []),(14142,.node []),(14174,.node []),(14190,.node []),(14195,.node []),(14198,.node []),(14202,.node []),(14204,.node []),(14718,.node []),(15222,.node []),(15228,.node []),(15286,.node []),(15710,.node []),(15740,.node []),(15996,.node []),(16060,.node []),(16188,.node []),(16214,.node []),(16220,.node []),(16236,.node []),(16244,.node []),(16248,.node []),(16284,.node []),(16308,.node [])]
theorem cert59 : tested word59 [15602, 12202, 16149, 12781, 7003, 14023, 3647, 511] 66 tree59 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert59
