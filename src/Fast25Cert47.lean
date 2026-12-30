module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word47 : List Nat := [3, 5, 25, 41, 50, 76, 81, 98, 100, 140, 146, 152, 164, 194]
def tree47 : Cert := .node [(4092,.node []),(7646,.node []),(7676,.node []),(7932,.node []),(8156,.node []),(11245,.node []),(11260,.node []),(12156,.node []),(12268,.node []),(15085,.node []),(15100,.node []),(15710,.node []),(15740,.node []),(15996,.node []),(16108,.node []),(16220,.node [])]
theorem cert47 : Quick74.tested word47 [16304, 7022, 11485, 13779, 13227, 11879, 7711, 511] 66 tree47 = true := by decide +kernel
end Review73
#print axioms Review73.cert47
