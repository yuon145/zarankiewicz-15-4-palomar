module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word62 : List Nat := [3, 12, 19, 37, 42, 52, 70, 84, 98, 137, 152, 168, 193, 208]
def tree62 : Cert := .node [(5886,.node []),(6078,.node []),(7932,.node []),(8060,.node []),(8124,.node []),(8156,.node [(15609,.node [])]),(12028,.node []),(12156,.node []),(12220,.node []),(12252,.node []),(13054,.node []),(13246,.node []),(14590,.node []),(14782,.node []),(15094,.node []),(15100,.node []),(15228,.node []),(15286,.node []),(15292,.node []),(15324,.node []),(15609,.node []),(15612,.node []),(15740,.node []),(15801,.node []),(15804,.node []),(15836,.node [])]
theorem cert62 : tested word62 [11762, 16042, 16149, 12781, 7003, 14023, 3647, 511] 66 tree62 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert62
