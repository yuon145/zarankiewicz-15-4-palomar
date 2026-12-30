module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word15 : List Nat := [3, 5, 25, 41, 50, 52, 74, 76, 82, 145, 164, 168, 194, 196]
def tree15 : Cert := .node [(4089,.node [(14238,.node [])]),(6110,.node [(15993,.node [])]),(6140,.node []),(7158,.node []),(7162,.node []),(7670,.node []),(7673,.node []),(7676,.node []),(7925,.node [(10206,.node []),(14238,.node []),(15290,.node [])]),(7929,.node [(10206,.node []),(14174,.node []),(14238,.node []),(15286,.node [])]),(8150,.node []),(8180,.node []),(8184,.node []),(10206,.node [(15989,.node []),(15993,.node [])]),(10233,.node []),(10236,.node []),(11254,.node [(15993,.node [])]),(11257,.node [(14238,.node [])]),(11258,.node [(15989,.node [])]),(12153,.node []),(14174,.node []),(14204,.node []),(14238,.node []),(14268,.node []),(15222,.node []),(15226,.node []),(15286,.node []),(15290,.node []),(15734,.node []),(15737,.node []),(15740,.node []),(15989,.node []),(15993,.node []),(16214,.node []),(16244,.node []),(16248,.node [])]
theorem cert15 : Quick74.tested word15 [15856, 11950, 7005, 14131, 15563, 13255, 3647, 511] 66 tree15 = true := by decide +kernel
end Review73
#print axioms Review73.cert15
