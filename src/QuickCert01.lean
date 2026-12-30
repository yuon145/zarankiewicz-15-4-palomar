module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word01 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 84, 137, 162, 176, 200, 208]
def tree01 : Cert := .node [(12030,.node []),(12254,.node []),(3838,.node []),(4030,.node []),(4062,.node []),(4086,.node []),(7102,.node []),(7998,.node []),(8110,.node []),(9982,.node []),(10174,.node []),(10206,.node []),(10230,.node []),(11006,.node []),(11230,.node []),(11518,.node []),(11742,.node []),(11902,.node []),(11966,.node []),(11998,.node []),(12014,.node []),(12022,.node []),(12026,.node []),(12028,.node []),(12126,.node []),(12190,.node []),(12238,.node []),(12246,.node []),(12250,.node []),(12252,.node []),(14590,.node []),(15038,.node []),(15100,.node []),(15324,.node []),(15486,.node []),(15598,.node []),(15934,.node []),(15996,.node []),(16046,.node []),(16108,.node []),(16220,.node []),(16332,.node [])]
theorem cert01 : tested word01 [15794, 15210, 16021, 11629, 5851, 13255, 3647, 511] 66 tree01 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert01
