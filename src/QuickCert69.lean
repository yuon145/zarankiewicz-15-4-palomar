module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word69 : List Nat := [3, 12, 19, 37, 42, 52, 70, 88, 98, 137, 152, 176, 193, 196]
def tree69 : Cert := .node [(12284,.node []),(15356,.node []),(15868,.node []),(16252,.node []),(4092,.node []),(6903,.node [(12268,.node []),(14204,.node []),(15740,.node []),(15801,.node []),(15804,.node []),(15836,.node []),(15852,.node []),(16236,.node []),(16248,.node [])]),(6910,.node [(15773,.node []),(15797,.node []),(15836,.node [])]),(7095,.node [(12268,.node []),(15612,.node [])]),(7102,.node []),(7143,.node [(12025,.node []),(12028,.node []),(12217,.node []),(12220,.node []),(12252,.node []),(15612,.node []),(15996,.node [])]),(7150,.node []),(7157,.node []),(7164,.node []),(7669,.node []),(7676,.node []),(8060,.node []),(10236,.node []),(10999,.node [(14204,.node []),(15836,.node [])]),(11006,.node [(15773,.node []),(15836,.node [])]),(11191,.node [(14204,.node [])]),(11198,.node []),(11239,.node []),(11246,.node [(15261,.node []),(15773,.node [])]),(11253,.node []),(11260,.node []),(11765,.node []),(11772,.node []),(12025,.node [(15324,.node [])]),(12028,.node []),(12156,.node []),(12217,.node []),(12220,.node []),(12252,.node [(14590,.node [])]),(12268,.node [(15261,.node [])]),(12273,.node []),(12276,.node []),(12280,.node []),(13308,.node []),(13820,.node []),(14204,.node [(14775,.node []),(15797,.node [])]),(14590,.node []),(14775,.node []),(14782,.node []),(14830,.node []),(14844,.node []),(15100,.node []),(15228,.node []),(15261,.node []),(15285,.node []),(15289,.node []),(15292,.node []),(15324,.node []),(15340,.node []),(15348,.node []),(15352,.node []),(15612,.node []),(15740,.node []),(15773,.node []),(15797,.node []),(15801,.node []),(15804,.node []),(15836,.node []),(15852,.node []),(15860,.node []),(15864,.node []),(15996,.node []),(16185,.node []),(16188,.node []),(16220,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert69 : tested word69 [11762, 16042, 8085, 14701, 13147, 14023, 3647, 511] 66 tree69 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert69
