module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word82 : List Nat := [3, 12, 19, 37, 42, 52, 73, 84, 98, 138, 152, 176, 193, 196]
def tree82 : Cert := .node [(6142,.node []),(7166,.node []),(14332,.node []),(2046,.node [(15581,.node [])]),(3070,.node [(15581,.node [])]),(5118,.node [(15581,.node [])]),(5630,.node []),(5886,.node [(15247,.node []),(15255,.node []),(15261,.node []),(15773,.node [])]),(6014,.node [(15247,.node []),(15773,.node [])]),(6078,.node [(15581,.node [])]),(6110,.node []),(6126,.node [(15159,.node []),(15255,.node [])]),(6134,.node [(15247,.node []),(15773,.node [])]),(6138,.node [(15247,.node []),(15773,.node [])]),(6140,.node []),(6654,.node []),(6910,.node []),(7038,.node [(15581,.node [])]),(7095,.node [(14076,.node [])]),(7102,.node []),(7134,.node []),(7150,.node []),(7158,.node [(15581,.node [])]),(7162,.node []),(7164,.node []),(7631,.node [(14142,.node [])]),(7646,.node [(14265,.node [])]),(7676,.node []),(8142,.node [(13239,.node []),(14265,.node [])]),(8172,.node []),(9214,.node [(15581,.node [])]),(10110,.node [(15581,.node []),(15773,.node []),(15821,.node [])]),(10236,.node []),(11134,.node [(15581,.node []),(15773,.node []),(15821,.node []),(16332,.node [])]),(11215,.node [(14076,.node []),(14204,.node []),(14324,.node []),(14328,.node []),(15228,.node []),(15740,.node []),(16236,.node [])]),(11230,.node [(14076,.node []),(16236,.node [])]),(13239,.node [(15740,.node []),(16236,.node [])]),(13246,.node []),(13308,.node []),(13820,.node [(15159,.node [])]),(14076,.node [(15159,.node [])]),(14142,.node [(15581,.node [])]),(14204,.node []),(14265,.node []),(14268,.node []),(14300,.node []),(14316,.node [(15159,.node [])]),(14324,.node []),(14328,.node []),(15159,.node []),(15166,.node []),(15228,.node []),(15247,.node []),(15255,.node []),(15261,.node []),(15262,.node []),(15324,.node []),(15581,.node []),(15740,.node []),(15773,.node []),(15821,.node []),(15836,.node []),(16236,.node []),(16332,.node [])]
theorem cert82 : tested word82 [12210, 15594, 8021, 14765, 13147, 14023, 3647, 511] 66 tree82 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert82
