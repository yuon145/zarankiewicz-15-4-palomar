module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word49 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 100, 138, 152, 176, 193, 208]
def tree49 : Cert := .node [(15102,.node [(7669,.node [])]),(5886,.node []),(6140,.node []),(6910,.node [(7669,.node [])]),(7164,.node []),(7669,.node [(9982,.node []),(11006,.node []),(13054,.node []),(13950,.node []),(14142,.node []),(14590,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15086,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(16206,.node [])]),(7676,.node [(15094,.node [])]),(8172,.node []),(9982,.node []),(10236,.node []),(11006,.node []),(13054,.node []),(13308,.node []),(13950,.node []),(14142,.node []),(14190,.node []),(14204,.node []),(14590,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15086,.node []),(15094,.node []),(15098,.node []),(15100,.node []),(15324,.node []),(16206,.node [])]
theorem cert49 : tested word49 [12146, 15786, 16021, 14701, 5083, 14023, 3647, 511] 66 tree49 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert49
