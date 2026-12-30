module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word84 : List Nat := [3, 12, 19, 37, 42, 52, 73, 88, 112, 138, 148, 161, 194, 196]
def tree84 : Cert := .node [(8158,.node []),(15356,.node []),(16348,.node []),(4062,.node [(15479,.node [])]),(5886,.node [(15695,.node []),(15703,.node []),(15709,.node []),(15773,.node []),(15833,.node [])]),(6014,.node [(15773,.node []),(15833,.node []),(16269,.node [])]),(6110,.node [(15479,.node [])]),(6140,.node [(12111,.node []),(15479,.node []),(15695,.node [])]),(6910,.node [(15773,.node [])]),(7038,.node []),(7134,.node []),(7164,.node [(12111,.node [])]),(7543,.node [(14076,.node [])]),(7646,.node []),(7902,.node []),(7926,.node [(15695,.node []),(15773,.node [])]),(8030,.node []),(8054,.node []),(8079,.node [(11260,.node []),(14590,.node [])]),(8094,.node [(15479,.node [])]),(8142,.node [(15479,.node [])]),(8150,.node []),(8154,.node []),(8156,.node []),(8180,.node [(12111,.node [])]),(11006,.node [(14237,.node []),(15773,.node []),(16269,.node [])]),(11134,.node [(14237,.node [])]),(11230,.node []),(11260,.node [(15479,.node [])]),(12111,.node [(13308,.node []),(14076,.node []),(15348,.node []),(16116,.node [])]),(12126,.node [(14076,.node [])]),(12252,.node [(15479,.node [])]),(13308,.node [(15479,.node []),(15695,.node [])]),(14076,.node [(14711,.node [])]),(14237,.node [(14590,.node []),(14718,.node [])]),(14300,.node []),(14590,.node []),(14711,.node []),(14718,.node []),(14814,.node []),(14841,.node []),(14844,.node []),(15100,.node []),(15228,.node []),(15292,.node [(15479,.node [])]),(15324,.node []),(15340,.node [(15479,.node [])]),(15348,.node []),(15352,.node []),(15479,.node []),(15695,.node []),(15703,.node []),(15709,.node []),(15710,.node []),(15773,.node []),(15833,.node []),(15836,.node []),(16092,.node []),(16116,.node []),(16220,.node []),(16269,.node []),(16284,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert84 : tested word84 [14258, 11754, 7125, 15661, 14939, 14023, 3647, 511] 66 tree84 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert84
