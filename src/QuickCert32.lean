module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word32 : List Nat := [3, 12, 19, 37, 42, 52, 69, 88, 112, 134, 137, 168, 194, 208]
def tree32 : Cert := .node [(14078,.node []),(14302,.node []),(16124,.node []),(5886,.node [(10229,.node [])]),(6110,.node []),(7932,.node [(10229,.node [])]),(8124,.node []),(8156,.node []),(8180,.node [(9982,.node [])]),(9982,.node []),(10205,.node [(14590,.node []),(15734,.node [])]),(10206,.node []),(10229,.node [(14590,.node [])]),(12028,.node []),(13054,.node []),(13278,.node []),(13566,.node []),(13790,.node []),(13950,.node []),(14014,.node []),(14046,.node []),(14062,.node []),(14070,.node []),(14074,.node []),(14076,.node []),(14142,.node []),(14174,.node []),(14198,.node []),(14238,.node []),(14265,.node []),(14268,.node []),(14286,.node []),(14294,.node []),(14298,.node []),(14300,.node []),(14324,.node []),(14590,.node []),(15086,.node []),(15100,.node []),(15606,.node []),(15612,.node []),(15734,.node []),(15996,.node []),(16060,.node []),(16092,.node []),(16102,.node []),(16108,.node []),(16116,.node []),(16120,.node []),(16188,.node []),(16220,.node []),(16230,.node []),(16244,.node [])]
theorem cert32 : tested word32 [15282, 11754, 15765, 13165, 7771, 14023, 3647, 511] 66 tree32 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert32
