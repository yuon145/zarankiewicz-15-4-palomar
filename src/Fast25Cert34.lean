module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word34 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 100, 146, 148, 164, 168, 193]
def tree34 : Cert := .node [(14078,.node []),(14270,.node []),(14326,.node []),(14332,.node []),(5886,.node []),(6078,.node [(12141,.node [])]),(6134,.node [(16173,.node [])]),(6137,.node [(15575,.node [])]),(6140,.node [(15575,.node [])]),(9982,.node []),(10174,.node []),(10230,.node []),(10236,.node []),(11006,.node [(14201,.node [])]),(11260,.node [(15575,.node [])]),(11518,.node [(14201,.node [])]),(11769,.node [(13950,.node []),(14046,.node []),(14142,.node []),(14254,.node [])]),(11772,.node []),(12014,.node [(15801,.node [])]),(12141,.node [(13758,.node []),(14238,.node []),(14266,.node [])]),(12268,.node [(13755,.node [])]),(13054,.node []),(13246,.node [(15575,.node [])]),(13302,.node []),(13308,.node [(15575,.node [])]),(13566,.node []),(13755,.node []),(13758,.node [(14197,.node [])]),(13783,.node [(15100,.node []),(15292,.node []),(16173,.node []),(16300,.node [])]),(13814,.node [(16173,.node [])]),(13817,.node []),(13820,.node []),(13950,.node []),(14014,.node []),(14046,.node [(15801,.node [])]),(14062,.node []),(14070,.node []),(14074,.node []),(14076,.node []),(14142,.node []),(14189,.node []),(14197,.node [(15804,.node [])]),(14198,.node [(15609,.node []),(15801,.node []),(15804,.node [])]),(14201,.node [(15575,.node []),(15606,.node [])]),(14204,.node []),(14238,.node [(15609,.node [])]),(14254,.node []),(14262,.node []),(14266,.node []),(14268,.node [(15575,.node [])]),(14294,.node [(15609,.node []),(16173,.node [])]),(14300,.node []),(14310,.node [(15801,.node [])]),(14316,.node []),(14322,.node [(16173,.node [])]),(14324,.node []),(14328,.node [(15575,.node [])]),(15094,.node []),(15100,.node []),(15292,.node [(15575,.node [])]),(15575,.node []),(15606,.node []),(15609,.node []),(15612,.node []),(15801,.node [(16102,.node [])]),(15804,.node []),(15981,.node []),(16102,.node []),(16108,.node []),(16173,.node []),(16300,.node [])]
theorem cert34 : Quick74.tested word34 [8176, 15694, 12989, 12179, 14699, 9959, 7711, 511] 66 tree34 = true := by decide +kernel
end Review73
#print axioms Review73.cert34
