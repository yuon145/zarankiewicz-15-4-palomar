module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word36 : List Nat := [3, 12, 19, 37, 42, 52, 69, 88, 112, 138, 152, 161, 194, 196]
def tree36 : Cert := .node [(3838,.node []),(4062,.node []),(6910,.node [(7669,.node []),(11765,.node []),(15773,.node []),(15797,.node []),(15801,.node []),(15860,.node [])]),(7119,.node [(12150,.node []),(12220,.node []),(12276,.node [])]),(7134,.node [(11639,.node [])]),(7415,.node [(15292,.node []),(15348,.node [])]),(7422,.node [(15348,.node [])]),(7543,.node []),(7631,.node [(12150,.node [])]),(7639,.node []),(7645,.node []),(7646,.node []),(7669,.node []),(7806,.node []),(7998,.node []),(8030,.node []),(8054,.node []),(11639,.node []),(11765,.node []),(12094,.node []),(12150,.node []),(12220,.node []),(12276,.node []),(15292,.node []),(15348,.node []),(15671,.node []),(15678,.node []),(15734,.node []),(15773,.node []),(15797,.node []),(15801,.node []),(15804,.node []),(15860,.node []),(16188,.node []),(16244,.node [])]
theorem cert36 : tested word36 [14258, 11754, 8085, 14701, 14939, 14023, 3647, 511] 66 tree36 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert36
