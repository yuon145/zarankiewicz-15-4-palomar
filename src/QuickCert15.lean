module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word15 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 137, 148, 168, 194, 208]
def tree15 : Cert := .node [(14078,.node []),(14302,.node []),(5886,.node [(12237,.node [])]),(6007,.node [(11742,.node []),(12028,.node []),(12252,.node [])]),(6078,.node [(12237,.node []),(16220,.node [])]),(6110,.node []),(6134,.node [(12028,.node []),(12237,.node [])]),(9982,.node []),(10205,.node [(15222,.node [])]),(10206,.node []),(11254,.node []),(11741,.node [(14014,.node [])]),(11742,.node []),(12028,.node []),(12237,.node []),(12246,.node []),(12252,.node []),(13054,.node []),(13246,.node []),(13278,.node []),(13302,.node []),(13566,.node []),(13790,.node []),(13950,.node []),(14014,.node []),(14046,.node []),(14062,.node []),(14070,.node []),(14074,.node []),(14076,.node []),(14174,.node []),(14238,.node []),(14286,.node []),(14294,.node []),(14298,.node []),(14300,.node []),(15222,.node []),(15334,.node []),(15710,.node []),(15822,.node []),(15996,.node []),(16108,.node []),(16214,.node []),(16220,.node []),(16326,.node []),(16332,.node [])]
theorem cert15 : tested word15 [15794, 12138, 15253, 13677, 6875, 14023, 3647, 511] 66 tree15 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert15
