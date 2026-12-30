module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word20 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 138, 152, 164, 193, 208]
def tree20 : Cert := .node [(5886,.node []),(6078,.node []),(6110,.node []),(6134,.node []),(7669,.node [(13054,.node []),(13950,.node []),(14142,.node []),(14174,.node [])]),(8124,.node []),(8180,.node []),(11229,.node [(13950,.node [])]),(11741,.node [(13950,.node [])]),(11742,.node []),(13054,.node []),(13246,.node []),(13278,.node []),(13302,.node []),(13566,.node []),(13758,.node []),(13790,.node []),(13814,.node []),(13950,.node []),(14142,.node []),(14174,.node []),(14195,.node []),(14198,.node []),(15774,.node []),(15830,.node [])]
theorem cert20 : tested word20 [12210, 15722, 14229, 14701, 6875, 14023, 3647, 511] 66 tree20 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert20
