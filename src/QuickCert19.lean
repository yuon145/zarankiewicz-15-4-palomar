module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word19 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 138, 152, 161, 196, 208]
def tree19 : Cert := .node [(3838,.node []),(4030,.node []),(4062,.node []),(4086,.node []),(7543,.node [(11230,.node [])]),(7607,.node []),(7614,.node []),(7669,.node [(11006,.node [])]),(7670,.node []),(7998,.node [(13277,.node []),(13789,.node [])]),(8054,.node [(13277,.node []),(13789,.node [])]),(8124,.node []),(8180,.node []),(11006,.node [(15773,.node []),(15829,.node [])]),(11198,.node [(15605,.node [])]),(11230,.node [(15605,.node [])]),(11254,.node []),(11518,.node []),(11639,.node []),(11703,.node []),(11710,.node []),(11741,.node []),(11742,.node []),(11765,.node []),(11766,.node []),(11902,.node [(13277,.node []),(13789,.node [])]),(12094,.node []),(12126,.node []),(12150,.node []),(13277,.node []),(13789,.node []),(15605,.node []),(15773,.node []),(15829,.node [])]
theorem cert19 : tested word19 [14258, 15722, 12181, 14701, 6875, 14023, 3647, 511] 66 tree19 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert19
