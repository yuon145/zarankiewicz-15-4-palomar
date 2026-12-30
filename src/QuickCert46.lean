module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word46 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 97, 138, 152, 176, 196, 208]
def tree46 : Cert := .node [(14332,.node []),(6140,.node []),(7164,.node []),(7676,.node []),(8172,.node [(15581,.node [])]),(9982,.node []),(10110,.node [(15069,.node []),(15581,.node [])]),(10230,.node []),(10236,.node []),(11006,.node []),(11127,.node [(14073,.node []),(14076,.node []),(14268,.node []),(14300,.node []),(14328,.node [])]),(11134,.node [(14073,.node []),(15581,.node [])]),(11254,.node [(14073,.node []),(15581,.node [])]),(11260,.node []),(11772,.node []),(12268,.node []),(13308,.node []),(13820,.node []),(14073,.node []),(14076,.node []),(14204,.node []),(14268,.node []),(14300,.node []),(14316,.node []),(14324,.node []),(14328,.node []),(15069,.node []),(15324,.node []),(15581,.node []),(15836,.node []),(16332,.node [])]
theorem cert46 : tested word46 [15986, 15786, 12181, 14701, 5083, 14023, 3647, 511] 66 tree46 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert46
