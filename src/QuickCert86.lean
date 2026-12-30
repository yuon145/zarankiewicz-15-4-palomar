module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word86 : List Nat := [3, 12, 19, 37, 42, 52, 74, 84, 97, 138, 152, 176, 193, 196]
def tree86 : Cert := .node [(5886,.node [(15255,.node [])]),(6014,.node []),(6110,.node []),(6134,.node []),(6910,.node []),(7038,.node [(15581,.node [])]),(7095,.node [(14076,.node [])]),(7134,.node []),(7158,.node [(15581,.node [])]),(7631,.node []),(7646,.node [(13239,.node [])]),(8142,.node [(13239,.node [])]),(13239,.node []),(14076,.node [(15159,.node [])]),(14324,.node []),(15159,.node []),(15255,.node []),(15581,.node [])]
theorem cert86 : tested word86 [12018, 15786, 8021, 14765, 13147, 14023, 3647, 511] 66 tree86 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert86
