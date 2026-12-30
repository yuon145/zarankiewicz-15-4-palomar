module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word23 : List Nat := [3, 12, 19, 37, 42, 52, 69, 84, 98, 138, 152, 176, 193, 200]
def tree23 : Cert := .node [(6014,.node [(15773,.node []),(15797,.node []),(15801,.node []),(15857,.node [])]),(6078,.node [(15733,.node [])]),(6110,.node [(15733,.node []),(15797,.node []),(15801,.node [])]),(6131,.node [(15740,.node []),(16236,.node []),(16300,.node [])]),(6134,.node [(15773,.node [])]),(7031,.node []),(7038,.node []),(7095,.node []),(7102,.node []),(7134,.node []),(7155,.node []),(7158,.node []),(7646,.node []),(8142,.node []),(14775,.node []),(14782,.node []),(15038,.node [(15733,.node [])]),(15278,.node []),(15733,.node []),(15740,.node []),(15773,.node []),(15797,.node []),(15801,.node []),(15804,.node []),(15836,.node []),(15857,.node []),(15860,.node []),(16236,.node []),(16300,.node []),(16332,.node []),(16356,.node [])]
theorem cert23 : tested word23 [12210, 15594, 16149, 6637, 13147, 14023, 3647, 511] 66 tree23 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert23
