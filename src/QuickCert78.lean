module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word78 : List Nat := [3, 12, 19, 37, 42, 52, 73, 84, 97, 138, 152, 176, 194, 196]
def tree78 : Cert := .node [(5886,.node [(15261,.node []),(15773,.node [])]),(6134,.node [(15773,.node [])]),(6910,.node [(15581,.node []),(15773,.node []),(15821,.node []),(15836,.node [])]),(7095,.node [(14076,.node [])]),(7158,.node [(15581,.node [])]),(14076,.node []),(14204,.node []),(14300,.node []),(14324,.node []),(15228,.node [(15581,.node [])]),(15261,.node []),(15324,.node []),(15581,.node []),(15740,.node []),(15773,.node []),(15821,.node []),(15836,.node []),(16236,.node []),(16332,.node [])]
theorem cert78 : tested word78 [16050, 11754, 8021, 14765, 13147, 14023, 3647, 511] 66 tree78 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert78
