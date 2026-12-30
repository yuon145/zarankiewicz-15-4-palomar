module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word09 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 138, 148, 161, 196, 224]
def tree09 : Cert := .node [(12254,.node []),(12284,.node []),(4062,.node []),(4092,.node []),(7646,.node [(12021,.node []),(12213,.node []),(15285,.node [])]),(7673,.node [(11998,.node []),(12190,.node [])]),(7676,.node [(12183,.node [])]),(8030,.node []),(8060,.node []),(8087,.node [(11258,.node []),(11772,.node []),(14844,.node [])]),(8094,.node [(11769,.node [])]),(8117,.node [(11742,.node [])]),(8124,.node []),(10206,.node []),(10230,.node []),(10233,.node []),(10234,.node []),(10236,.node []),(11230,.node []),(11254,.node []),(11258,.node []),(11260,.node [(14223,.node [])]),(11742,.node [(12021,.node [])]),(11769,.node [(14223,.node [])]),(11772,.node [(14223,.node [])]),(11998,.node []),(12021,.node [(13790,.node []),(14235,.node []),(14238,.node []),(15836,.node [])]),(12028,.node [(14223,.node []),(14231,.node []),(14235,.node [])]),(12126,.node []),(12156,.node [(14223,.node [])]),(12183,.node []),(12190,.node []),(12213,.node []),(12220,.node []),(12238,.node [(15285,.node [])]),(12246,.node []),(12250,.node []),(12252,.node []),(12268,.node [(15285,.node [])]),(12273,.node []),(12276,.node []),(12280,.node []),(13790,.node []),(14171,.node []),(14174,.node []),(14223,.node [(15228,.node [])]),(14231,.node []),(14235,.node []),(14238,.node []),(14841,.node []),(14844,.node []),(15228,.node []),(15285,.node []),(15292,.node []),(15833,.node []),(15836,.node []),(16220,.node []),(16277,.node []),(16284,.node [])]
theorem cert09 : Quick74.tested word09 [14320, 15534, 11101, 15667, 15051, 6087, 3647, 511] 66 tree09 = true := by decide +kernel
end Review73
#print axioms Review73.cert09
