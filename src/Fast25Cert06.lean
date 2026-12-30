module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word06 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 81, 138, 148, 162, 196, 224]
def tree06 : Cert := .node [(10233,.node [(15582,.node []),(16023,.node []),(16030,.node []),(16284,.node [])]),(10234,.node [(15285,.node []),(16023,.node []),(16277,.node []),(16284,.node [])]),(10236,.node [(16023,.node [])]),(14841,.node []),(14842,.node []),(14844,.node []),(15285,.node []),(15290,.node []),(15292,.node []),(15582,.node []),(15833,.node []),(15836,.node []),(16023,.node []),(16030,.node []),(16277,.node []),(16284,.node [])]
theorem cert06 : Quick74.tested word06 [16112, 13742, 11101, 15667, 15051, 6087, 3647, 511] 66 tree06 = true := by decide +kernel
end Review73
#print axioms Review73.cert06
