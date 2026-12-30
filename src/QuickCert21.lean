module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word21 : List Nat := [3, 12, 19, 37, 42, 52, 69, 84, 98, 137, 152, 168, 194, 208]
def tree21 : Cert := .node [(14206,.node []),(6014,.node [(16353,.node [])]),(6078,.node []),(6110,.node [(16297,.node [])]),(6131,.node [(12156,.node []),(15996,.node []),(16060,.node []),(16236,.node [])]),(6134,.node []),(10110,.node []),(11254,.node []),(12156,.node [(13299,.node []),(15331,.node [])]),(12220,.node []),(12252,.node []),(12276,.node []),(13182,.node []),(13246,.node []),(13278,.node []),(13299,.node [(15996,.node [])]),(13302,.node []),(13694,.node []),(13950,.node []),(14142,.node []),(14174,.node []),(14190,.node []),(14195,.node []),(14198,.node []),(14202,.node []),(14204,.node []),(14265,.node []),(14268,.node []),(14300,.node []),(14321,.node []),(14324,.node []),(15094,.node []),(15331,.node [(15996,.node [])]),(15334,.node []),(15996,.node []),(16060,.node []),(16092,.node []),(16116,.node []),(16236,.node []),(16297,.node []),(16300,.node []),(16332,.node []),(16353,.node []),(16356,.node [])]
theorem cert21 : tested word21 [15794, 12010, 16149, 12781, 7003, 14023, 3647, 511] 66 tree21 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert21
