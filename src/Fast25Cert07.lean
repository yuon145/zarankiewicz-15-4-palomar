module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word07 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 81, 138, 162, 164, 196, 208]
def tree07 : Cert := .node [(8030,.node []),(10234,.node []),(10236,.node []),(11257,.node [(15582,.node []),(16030,.node []),(16284,.node [])]),(11258,.node [(14261,.node []),(16277,.node []),(16284,.node [])]),(11260,.node []),(11998,.node []),(12126,.node []),(12250,.node []),(12252,.node []),(12266,.node [(14261,.node [])]),(12268,.node []),(13817,.node []),(13820,.node []),(14204,.node []),(14261,.node []),(14268,.node []),(15582,.node []),(15833,.node []),(15836,.node []),(15966,.node []),(16030,.node []),(16220,.node []),(16277,.node []),(16284,.node [])]
theorem cert07 : Quick74.tested word07 [16112, 14766, 10077, 15667, 7883, 13255, 3647, 511] 66 tree07 = true := by decide +kernel
end Review73
#print axioms Review73.cert07
