module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word23 : List Nat := [3, 5, 25, 41, 50, 52, 74, 82, 84, 140, 162, 164, 193, 200]
def tree23 : Cert := .node [(15838,.node []),(16301,.node []),(16348,.node []),(16364,.node []),(6110,.node [(12141,.node []),(12205,.node []),(15789,.node []),(16045,.node []),(16297,.node [])]),(7646,.node [(12141,.node []),(14253,.node []),(15277,.node []),(16045,.node []),(16173,.node [])]),(8045,.node [(10206,.node []),(11742,.node []),(14814,.node []),(15774,.node []),(15830,.node [])]),(8109,.node [(10206,.node []),(13790,.node []),(14814,.node []),(15582,.node []),(15710,.node [])]),(8150,.node [(16045,.node [])]),(8153,.node []),(8156,.node []),(8166,.node []),(8169,.node [(14814,.node [])]),(8172,.node []),(10206,.node [(15789,.node []),(16045,.node [])]),(11742,.node [(14253,.node []),(15277,.node []),(16045,.node []),(16173,.node [])]),(12141,.node [(14814,.node []),(15774,.node [])]),(12205,.node [(13790,.node []),(14814,.node []),(15582,.node []),(15710,.node [])]),(12246,.node []),(12249,.node []),(12252,.node []),(12262,.node []),(12265,.node []),(12268,.node []),(13790,.node []),(14076,.node []),(14204,.node []),(14253,.node []),(14300,.node []),(14316,.node []),(14814,.node []),(15100,.node []),(15228,.node []),(15277,.node []),(15324,.node []),(15340,.node []),(15582,.node []),(15710,.node []),(15774,.node []),(15789,.node []),(15822,.node []),(15830,.node []),(15834,.node []),(15836,.node []),(15846,.node []),(15850,.node []),(15852,.node []),(16045,.node []),(16092,.node []),(16108,.node []),(16173,.node []),(16220,.node []),(16236,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16284,.node []),(16293,.node []),(16297,.node []),(16300,.node []),(16332,.node []),(16340,.node []),(16344,.node []),(16356,.node []),(16360,.node [])]
theorem cert23 : Quick74.tested word23 [12272, 15150, 13533, 7603, 15947, 13255, 3647, 511] 66 tree23 = true := by decide +kernel
end Review73
#print axioms Review73.cert23
