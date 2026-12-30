module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word11 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 133, 152, 168, 194, 208]
def tree11 : Cert := .node [(4061,.node [(13950,.node []),(14142,.node []),(14198,.node []),(15222,.node []),(15334,.node [])]),(4085,.node [(5886,.node []),(9982,.node []),(13054,.node []),(13950,.node []),(14142,.node []),(14174,.node [])]),(5886,.node [(10229,.node []),(11253,.node []),(12021,.node [])]),(6071,.node [(12025,.node []),(12028,.node []),(15996,.node [])]),(6078,.node [(11997,.node []),(12021,.node [])]),(6110,.node [(11127,.node []),(12021,.node [])]),(6134,.node [(11997,.node []),(12021,.node []),(12025,.node []),(12028,.node [])]),(9982,.node []),(10103,.node []),(10167,.node [(15996,.node [])]),(10174,.node []),(10205,.node []),(10206,.node []),(10229,.node []),(10230,.node []),(11127,.node []),(11191,.node [(14174,.node []),(15996,.node [])]),(11229,.node []),(11253,.node []),(11254,.node []),(11997,.node [(13246,.node []),(14142,.node [])]),(12021,.node [(13246,.node []),(14142,.node [])]),(12025,.node []),(12028,.node []),(13054,.node []),(13246,.node []),(13278,.node []),(13302,.node []),(13950,.node []),(14142,.node []),(14174,.node []),(14198,.node []),(15222,.node []),(15334,.node []),(15996,.node [])]
theorem cert11 : tested word11 [15794, 12138, 15765, 13165, 6875, 14023, 3647, 511] 66 tree11 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert11
