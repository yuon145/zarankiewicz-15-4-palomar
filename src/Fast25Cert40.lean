module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word40 : List Nat := [3, 5, 25, 41, 50, 74, 82, 84, 100, 138, 148, 164, 168, 193]
def tree40 : Cert := .node [(14206,.node []),(16124,.node []),(16252,.node []),(3838,.node []),(3963,.node [(14268,.node [])]),(3966,.node []),(5886,.node []),(6014,.node []),(6071,.node [(12156,.node []),(15609,.node []),(15612,.node []),(15737,.node []),(15740,.node [])]),(6078,.node [(15609,.node []),(15737,.node [])]),(6126,.node [(15737,.node []),(16213,.node [])]),(7095,.node [(10110,.node []),(11902,.node []),(12028,.node []),(13694,.node []),(15609,.node []),(15612,.node [])]),(7863,.node []),(7926,.node []),(7932,.node []),(7991,.node [(11006,.node [])]),(8023,.node [(11006,.node []),(13294,.node []),(14316,.node [])]),(8051,.node []),(8054,.node []),(8060,.node []),(10110,.node []),(11006,.node []),(11902,.node []),(12028,.node []),(12156,.node []),(13054,.node []),(13182,.node []),(13246,.node []),(13294,.node []),(13691,.node [(16092,.node [])]),(13694,.node [(16085,.node [])]),(13950,.node []),(14076,.node []),(14142,.node []),(14167,.node [(15612,.node [])]),(14174,.node [(15609,.node [])]),(14190,.node []),(14198,.node []),(14202,.node []),(14204,.node []),(14268,.node []),(14316,.node []),(15094,.node []),(15100,.node []),(15228,.node []),(15292,.node []),(15340,.node []),(15609,.node []),(15612,.node []),(15737,.node []),(15740,.node []),(15959,.node []),(15990,.node []),(15996,.node []),(16060,.node []),(16085,.node []),(16092,.node []),(16108,.node []),(16116,.node []),(16120,.node []),(16188,.node []),(16213,.node []),(16220,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert40 : Quick74.tested word40 [8176, 15758, 12925, 11731, 15147, 9959, 7711, 511] 66 tree40 = true := by decide +kernel
end Review73
#print axioms Review73.cert40
