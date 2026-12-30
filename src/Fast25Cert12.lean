module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word12 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 140, 148, 161, 194, 224]
def tree12 : Cert := .node [(12281,.node []),(12284,.node []),(4089,.node [(15582,.node [])]),(4092,.node []),(7646,.node [(12021,.node []),(12025,.node []),(12213,.node []),(12217,.node [])]),(7673,.node []),(7676,.node []),(8057,.node []),(8060,.node []),(8109,.node []),(8117,.node [(11742,.node []),(15582,.node [])]),(8121,.node [(11742,.node []),(15582,.node [])]),(8124,.node []),(10233,.node [(15582,.node [])]),(10234,.node []),(10236,.node []),(11254,.node [(14187,.node [])]),(11257,.node []),(11260,.node [(14187,.node [])]),(11742,.node [(12021,.node []),(14187,.node []),(14253,.node [])]),(11769,.node []),(11772,.node []),(12013,.node []),(12021,.node [(15582,.node []),(15822,.node [])]),(12025,.node []),(12028,.node []),(12153,.node []),(12156,.node []),(12205,.node []),(12213,.node [(15582,.node []),(15822,.node [])]),(12217,.node []),(12220,.node []),(12249,.node []),(12252,.node []),(12265,.node []),(12268,.node []),(12273,.node [(15582,.node [])]),(12276,.node [(15582,.node [])]),(12280,.node []),(14187,.node []),(14251,.node []),(14253,.node [(15582,.node [])]),(15582,.node []),(15612,.node []),(15822,.node []),(15852,.node []),(15996,.node []),(16060,.node []),(16236,.node []),(16300,.node [])]
theorem cert12 : Quick74.tested word12 [14320, 11950, 14685, 15667, 15051, 6087, 3647, 511] 66 tree12 = true := by decide +kernel
end Review73
#print axioms Review73.cert12
