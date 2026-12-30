module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word29 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 100, 138, 148, 161, 176, 196]
def tree29 : Cert := .node [(3838,.node []),(4030,.node [(14043,.node [])]),(4055,.node []),(4086,.node []),(4092,.node []),(5886,.node []),(6075,.node [(11998,.node [])]),(6078,.node []),(6103,.node []),(6134,.node []),(6137,.node []),(6140,.node []),(7158,.node []),(8180,.node []),(8184,.node []),(10171,.node []),(10174,.node []),(10199,.node []),(11518,.node []),(11769,.node []),(11772,.node []),(11966,.node [(13271,.node [])]),(11991,.node [(13246,.node [])]),(11998,.node [(13243,.node [])]),(12220,.node []),(12245,.node []),(12252,.node []),(13243,.node []),(13246,.node []),(13271,.node []),(13566,.node []),(14011,.node []),(14014,.node []),(14031,.node []),(14039,.node []),(14043,.node []),(14046,.node [])]
theorem cert29 : Quick74.tested word29 [14320, 15694, 6845, 15763, 11115, 9959, 7711, 511] 66 tree29 = true := by decide +kernel
end Review73
#print axioms Review73.cert29
