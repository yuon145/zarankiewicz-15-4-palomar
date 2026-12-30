module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word33 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 100, 140, 148, 161, 176, 194]
def tree33 : Cert := .node [(4089,.node []),(4092,.node [(14139,.node [])]),(6075,.node [(12237,.node [])]),(6137,.node []),(6140,.node []),(7158,.node [(14139,.node []),(14251,.node []),(16297,.node [])]),(8169,.node [(11710,.node []),(11735,.node [])]),(8180,.node []),(8184,.node []),(10171,.node []),(11223,.node []),(11518,.node [(14139,.node [])]),(11707,.node []),(11710,.node []),(11735,.node []),(11766,.node []),(11769,.node []),(11772,.node [(15303,.node [])]),(12211,.node []),(12217,.node []),(12220,.node [(15303,.node [])]),(12237,.node [(14139,.node [])]),(12243,.node []),(12245,.node []),(12249,.node []),(12252,.node []),(14139,.node []),(14251,.node []),(14285,.node []),(15303,.node []),(15849,.node []),(16297,.node []),(16325,.node []),(16329,.node [])]
theorem cert33 : Quick74.tested word33 [14320, 8014, 14525, 15763, 11115, 9959, 7711, 511] 66 tree33 = true := by decide +kernel
end Review73
#print axioms Review73.cert33
