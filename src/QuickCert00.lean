module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word00 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 84, 137, 152, 162, 208, 224]
def tree00 : Cert := .node [(7934,.node []),(14078,.node []),(15998,.node []),(16110,.node []),(3838,.node [(16329,.node [])]),(4030,.node [(14297,.node []),(16329,.node [])]),(4062,.node [(16105,.node [])]),(4086,.node [(14073,.node []),(16105,.node [])]),(5886,.node []),(6910,.node [(16329,.node [])]),(7102,.node [(14073,.node []),(14297,.node []),(16105,.node []),(16329,.node [])]),(7134,.node [(15479,.node []),(16105,.node [])]),(7158,.node [(14073,.node []),(16043,.node []),(16105,.node [])]),(7422,.node [(15247,.node [])]),(7806,.node []),(7870,.node []),(7902,.node []),(7918,.node []),(7926,.node []),(7930,.node []),(7932,.node []),(8124,.node []),(8156,.node [(12203,.node [])]),(8180,.node [(12203,.node [])]),(9982,.node []),(10174,.node [(16329,.node [])]),(10206,.node [(15479,.node [])]),(10230,.node [(16105,.node [])]),(11902,.node []),(12014,.node []),(12094,.node [(14297,.node []),(16329,.node [])]),(12126,.node []),(12150,.node [(14073,.node []),(15247,.node []),(16105,.node [])]),(12203,.node [(14300,.node []),(16220,.node [])]),(12206,.node [(14297,.node [])]),(12238,.node [(15479,.node [])]),(12262,.node [(14073,.node [])]),(13054,.node []),(13278,.node [(15479,.node [])]),(13566,.node [(15247,.node [])]),(13950,.node []),(14014,.node []),(14046,.node []),(14062,.node []),(14070,.node []),(14073,.node []),(14074,.node []),(14076,.node []),(14297,.node []),(14300,.node []),(14974,.node []),(15086,.node []),(15198,.node []),(15247,.node []),(15310,.node []),(15479,.node []),(15486,.node []),(15598,.node []),(15934,.node []),(15966,.node []),(15979,.node []),(15982,.node []),(15990,.node []),(15994,.node []),(15996,.node []),(16043,.node []),(16046,.node []),(16078,.node []),(16102,.node []),(16105,.node []),(16106,.node []),(16108,.node []),(16220,.node []),(16329,.node []),(16332,.node [])]
theorem cert00 : tested word00 [15794, 14186, 16021, 14701, 10971, 6087, 3647, 511] 66 tree00 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert00
