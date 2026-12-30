module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word77 : List Nat := [3, 12, 19, 37, 42, 52, 73, 84, 97, 138, 152, 164, 194, 208]
def tree77 : Cert := .node [(5886,.node []),(6134,.node []),(7932,.node []),(8060,.node []),(8156,.node []),(8180,.node []),(12156,.node []),(12252,.node []),(13054,.node []),(13302,.node []),(15228,.node []),(15324,.node []),(15740,.node []),(15836,.node [])]
theorem cert77 : tested word77 [16050, 11754, 14165, 14765, 7003, 14023, 3647, 511] 66 tree77 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert77
