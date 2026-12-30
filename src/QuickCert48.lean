module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word48 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 100, 137, 152, 176, 194, 208]
def tree48 : Cert := .node [(8188,.node []),(15102,.node []),(4092,.node []),(5886,.node []),(6140,.node []),(6910,.node []),(7164,.node []),(7669,.node [(11006,.node []),(13054,.node []),(13950,.node []),(14142,.node []),(15038,.node []),(15070,.node [])]),(7676,.node []),(7902,.node []),(7932,.node []),(8060,.node []),(8124,.node []),(8156,.node []),(8172,.node []),(8180,.node []),(8184,.node []),(11006,.node []),(13054,.node []),(13308,.node []),(13566,.node []),(13820,.node []),(13950,.node []),(14142,.node []),(14190,.node []),(14204,.node []),(14590,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15086,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(15324,.node []),(15582,.node []),(15609,.node []),(15612,.node []),(15836,.node []),(15966,.node []),(15993,.node []),(15996,.node []),(16158,.node []),(16206,.node []),(16220,.node [])]
theorem cert48 : tested word48 [15730, 12202, 16021, 14701, 5083, 14023, 3647, 511] 66 tree48 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert48
