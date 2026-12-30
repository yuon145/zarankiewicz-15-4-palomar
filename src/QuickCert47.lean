module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word47 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 98, 137, 152, 176, 196, 208]
def tree47 : Cert := .node [(8188,.node []),(4092,.node []),(6140,.node []),(7164,.node []),(7676,.node []),(7929,.node []),(7932,.node []),(8060,.node []),(8124,.node []),(8156,.node []),(8172,.node [(15581,.node [])]),(8180,.node []),(8184,.node []),(11006,.node []),(11198,.node [(15581,.node [])]),(11246,.node [(15581,.node [])]),(11260,.node []),(11772,.node []),(12156,.node []),(13308,.node []),(13820,.node []),(14204,.node []),(15069,.node []),(15324,.node []),(15581,.node []),(15836,.node []),(16220,.node [])]
theorem cert47 : tested word47 [15730, 16042, 12181, 14701, 5083, 14023, 3647, 511] 66 tree47 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert47
