module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word22 : List Nat := [3, 5, 25, 41, 50, 52, 74, 81, 104, 140, 148, 162, 194, 196]
def tree22 : Cert := .node [(6138,.node [(15285,.node []),(16277,.node [])]),(7899,.node [(11254,.node [])]),(7915,.node [(11254,.node []),(15286,.node [])]),(8091,.node [(11254,.node [])]),(8107,.node []),(11254,.node []),(11258,.node [(16045,.node [])]),(14261,.node []),(14265,.node []),(15285,.node []),(15286,.node []),(15289,.node []),(15290,.node []),(16045,.node []),(16173,.node []),(16277,.node []),(16281,.node []),(16293,.node []),(16297,.node [])]
theorem cert22 : Quick74.tested word22 [16240, 10158, 6621, 15539, 15179, 14023, 3647, 511] 66 tree22 = true := by decide +kernel
end Review73
#print axioms Review73.cert22
