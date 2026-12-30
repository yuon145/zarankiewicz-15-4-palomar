module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word83 : List Nat := [3, 12, 19, 37, 42, 52, 73, 88, 100, 138, 148, 161, 194, 208]
def tree83 : Cert := .node [(5886,.node [(15833,.node [])]),(6140,.node []),(6910,.node []),(7164,.node []),(7543,.node [(11260,.node []),(12252,.node [])]),(7902,.node []),(7926,.node []),(8054,.node []),(8079,.node [(11260,.node []),(14590,.node [])]),(8094,.node []),(8150,.node []),(8156,.node []),(8180,.node []),(11006,.node []),(11260,.node []),(12252,.node []),(13950,.node [(14841,.node []),(15833,.node [])]),(14590,.node []),(14841,.node []),(14844,.node []),(14974,.node []),(15166,.node []),(15222,.node []),(15228,.node []),(15833,.node []),(15836,.node []),(15966,.node []),(15990,.node []),(16158,.node []),(16214,.node []),(16220,.node [])]
theorem cert83 : tested word83 [14258, 11754, 15061, 15661, 7003, 14023, 3647, 511] 66 tree83 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert83
