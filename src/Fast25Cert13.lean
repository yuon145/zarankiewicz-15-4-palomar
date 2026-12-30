module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word13 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 140, 148, 162, 193, 224]
def tree13 : Cert := .node [(14329,.node []),(14332,.node []),(16364,.node []),(6137,.node [(15582,.node [])]),(6140,.node []),(7161,.node []),(7164,.node [(12139,.node []),(12203,.node []),(14187,.node [])]),(7646,.node [(12013,.node []),(12139,.node []),(12203,.node []),(12205,.node []),(14073,.node []),(14265,.node [])]),(7917,.node [(13818,.node [])]),(8027,.node [(14076,.node []),(14268,.node []),(16300,.node [])]),(8043,.node [(13308,.node []),(13820,.node [])]),(8109,.node [(13818,.node [])]),(8153,.node []),(8156,.node []),(8169,.node []),(8172,.node []),(10233,.node [(15582,.node [])]),(10234,.node []),(10236,.node []),(12013,.node [(13790,.node [])]),(12139,.node [(13308,.node []),(13790,.node [])]),(12203,.node []),(12205,.node [(13790,.node []),(14171,.node []),(15582,.node [])]),(12265,.node []),(12266,.node []),(12268,.node []),(13305,.node []),(13308,.node []),(13790,.node []),(13814,.node []),(13817,.node []),(13818,.node []),(13820,.node []),(14061,.node []),(14069,.node []),(14073,.node []),(14076,.node []),(14171,.node []),(14187,.node []),(14201,.node []),(14202,.node []),(14204,.node []),(14253,.node []),(14261,.node []),(14265,.node []),(14268,.node []),(14297,.node []),(14300,.node []),(14313,.node []),(14316,.node []),(14321,.node [(15582,.node [])]),(14324,.node []),(14328,.node []),(15100,.node []),(15340,.node []),(15582,.node []),(15822,.node []),(15846,.node []),(15850,.node []),(15852,.node []),(16092,.node []),(16108,.node []),(16234,.node []),(16236,.node []),(16300,.node []),(16332,.node []),(16356,.node []),(16360,.node [])]
theorem cert13 : Quick74.tested word13 [12272, 13998, 14685, 15667, 15051, 6087, 3647, 511] 66 tree13 = true := by decide +kernel
end Review73
#print axioms Review73.cert13
