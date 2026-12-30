module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word14 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 140, 162, 164, 193, 208]
def tree14 : Cert := .node [(15356,.node []),(16109,.node []),(16364,.node []),(6137,.node [(16230,.node [])]),(6140,.node []),(7161,.node [(16230,.node [])]),(7164,.node []),(7646,.node [(12205,.node []),(14069,.node []),(15093,.node [])]),(7917,.node [(14838,.node [])]),(8109,.node [(14838,.node [])]),(8153,.node [(15222,.node [])]),(8156,.node []),(8169,.node [(15222,.node [])]),(8172,.node []),(11254,.node []),(11257,.node [(15582,.node [])]),(11260,.node []),(12013,.node [(14814,.node [])]),(12205,.node [(14814,.node []),(15582,.node [])]),(12262,.node []),(12265,.node []),(12268,.node []),(13308,.node []),(14061,.node [(14842,.node [])]),(14069,.node [(15850,.node [])]),(14073,.node [(14814,.node []),(15222,.node []),(15228,.node []),(15846,.node []),(16230,.node [])]),(14076,.node []),(14316,.node []),(14814,.node []),(14838,.node [(16089,.node [])]),(14842,.node [(16085,.node [])]),(14844,.node []),(15085,.node []),(15093,.node []),(15097,.node []),(15100,.node []),(15222,.node [(16089,.node [])]),(15228,.node []),(15292,.node []),(15324,.node []),(15340,.node []),(15348,.node []),(15352,.node []),(15582,.node []),(15597,.node []),(15822,.node []),(15846,.node []),(15850,.node []),(15852,.node []),(15981,.node []),(16045,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16092,.node []),(16101,.node []),(16105,.node []),(16108,.node []),(16230,.node []),(16236,.node []),(16300,.node []),(16332,.node []),(16356,.node []),(16360,.node [])]
theorem cert14 : Quick74.tested word14 [12272, 15022, 13661, 15667, 7883, 13255, 3647, 511] 66 tree14 = true := by decide +kernel
end Review73
#print axioms Review73.cert14
