module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word85 : List Nat := [3, 12, 19, 37, 42, 52, 74, 84, 97, 138, 152, 164, 193, 208]
def tree85 : Cert := .node [(5886,.node []),(6014,.node []),(6110,.node []),(6134,.node []),(7932,.node [(11215,.node [])]),(8180,.node [(11215,.node [])]),(11215,.node [(14142,.node [])]),(13054,.node []),(13182,.node []),(13278,.node []),(13302,.node []),(13694,.node []),(14142,.node [])]
theorem cert85 : tested word85 [12018, 15786, 14165, 14765, 7003, 14023, 3647, 511] 66 tree85 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert85
