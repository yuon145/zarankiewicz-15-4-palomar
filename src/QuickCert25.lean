module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word25 : List Nat := [3, 12, 19, 37, 42, 52, 69, 84, 104, 138, 152, 161, 194, 208]
def tree25 : Cert := .node [(7543,.node [(15070,.node [])]),(7806,.node [(15857,.node [])]),(7870,.node [(15833,.node []),(15857,.node [])]),(7902,.node [(15731,.node []),(15801,.node []),(15857,.node [])]),(7926,.node [(15737,.node []),(15801,.node []),(15833,.node [])]),(11639,.node [(15070,.node [])]),(11902,.node []),(12094,.node []),(12150,.node []),(12156,.node []),(12220,.node []),(12252,.node []),(12276,.node []),(14974,.node []),(15038,.node [(15731,.node [])]),(15070,.node [(15731,.node [])]),(15094,.node []),(15486,.node []),(15678,.node []),(15731,.node []),(15734,.node []),(15737,.node []),(15740,.node []),(15801,.node []),(15804,.node []),(15833,.node []),(15836,.node []),(15857,.node []),(15860,.node [])]
theorem cert25 : tested word25 [14258, 11754, 16149, 14573, 7003, 14023, 3647, 511] 66 tree25 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert25
