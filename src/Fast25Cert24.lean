module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word24 : List Nat := [3, 5, 25, 41, 50, 52, 74, 82, 100, 140, 146, 164, 193, 200]
def tree24 : Cert := .node [(6110,.node []),(8045,.node []),(8156,.node []),(8172,.node []),(14204,.node []),(15100,.node [])]
theorem cert24 : Quick74.tested word24 [12272, 15150, 13533, 7603, 15179, 14023, 3647, 511] 66 tree24 = true := by decide +kernel
end Review73
#print axioms Review73.cert24
