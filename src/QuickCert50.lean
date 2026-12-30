module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word50 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 104, 134, 152, 176, 193, 208]
def tree50 : Cert := .node [(8188,.node []),(15102,.node []),(15356,.node []),(4092,.node []),(5886,.node []),(6140,.node []),(6910,.node []),(7164,.node []),(7676,.node [(15094,.node [])]),(7902,.node []),(7932,.node []),(8060,.node []),(8124,.node []),(8156,.node [(14142,.node [])]),(8172,.node []),(8180,.node [(14590,.node [])]),(8184,.node []),(9982,.node []),(10236,.node []),(11006,.node []),(11260,.node []),(11997,.node [(14142,.node []),(15286,.node [])]),(11998,.node []),(12021,.node []),(12025,.node []),(12028,.node []),(13054,.node []),(13308,.node []),(13950,.node []),(14142,.node []),(14190,.node []),(14204,.node []),(14590,.node []),(14844,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15086,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(15166,.node []),(15214,.node []),(15228,.node []),(15286,.node []),(15292,.node []),(15324,.node []),(15334,.node []),(15340,.node []),(15348,.node []),(15352,.node []),(15966,.node []),(15996,.node [])]
theorem cert50 : tested word50 [12146, 15786, 15765, 14957, 5083, 14023, 3647, 511] 66 tree50 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert50
