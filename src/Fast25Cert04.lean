module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word04 : List Nat := [3, 5, 25, 41, 50, 52, 73, 82, 100, 138, 148, 162, 196, 200]
def tree04 : Cert := .node [(16279,.node []),(16286,.node []),(16348,.node []),(7902,.node [(15271,.node [])]),(8023,.node [(12268,.node [])]),(8087,.node []),(8094,.node []),(8147,.node []),(8150,.node []),(8156,.node []),(11998,.node []),(12183,.node []),(12190,.node []),(12199,.node []),(12246,.node []),(12252,.node []),(12262,.node []),(12268,.node []),(14076,.node []),(14223,.node []),(14231,.node []),(14235,.node []),(14238,.node []),(14300,.node []),(15100,.node [(15759,.node [])]),(15228,.node []),(15255,.node []),(15262,.node []),(15271,.node []),(15324,.node []),(15340,.node []),(15759,.node []),(15767,.node []),(15771,.node []),(15774,.node []),(15833,.node []),(15836,.node []),(16023,.node []),(16030,.node []),(16039,.node []),(16092,.node []),(16108,.node []),(16151,.node []),(16158,.node []),(16220,.node []),(16263,.node []),(16270,.node []),(16275,.node []),(16277,.node []),(16278,.node []),(16282,.node []),(16284,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert04 : Quick74.tested word04 [16304, 13678, 10973, 7603, 15179, 14023, 3647, 511] 66 tree04 = true := by decide +kernel
end Review73
#print axioms Review73.cert04
