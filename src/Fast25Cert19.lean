module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word19 : List Nat := [3, 5, 25, 41, 50, 52, 74, 81, 100, 140, 146, 168, 194, 196]
def tree19 : Cert := .node [(8188,.node []),(15838,.node []),(15868,.node []),(4089,.node [(14238,.node []),(15822,.node [])]),(4092,.node []),(6110,.node []),(6140,.node []),(7161,.node [(14238,.node []),(15774,.node [])]),(7164,.node []),(7646,.node []),(7676,.node []),(7926,.node [(10203,.node [])]),(7932,.node []),(8023,.node [(10233,.node []),(10236,.node [])]),(8039,.node [(10233,.node []),(10236,.node []),(11742,.node []),(11769,.node []),(11772,.node []),(15774,.node [])]),(8045,.node [(10206,.node []),(14238,.node [])]),(8053,.node [(10203,.node []),(10206,.node [])]),(8054,.node [(10203,.node [])]),(8057,.node [(10206,.node [])]),(8060,.node [(10203,.node [])]),(8124,.node [(10203,.node [])]),(8150,.node [(10233,.node [])]),(8156,.node []),(8172,.node [(10203,.node []),(11739,.node [])]),(8180,.node [(10203,.node [])]),(8184,.node []),(10203,.node [(15852,.node []),(16060,.node [])]),(10206,.node [(15725,.node [])]),(10233,.node [(15822,.node [])]),(10236,.node []),(11739,.node []),(11742,.node []),(11769,.node []),(11772,.node []),(12022,.node [(14841,.node []),(15725,.node [])]),(12025,.node [(14238,.node []),(15822,.node []),(15852,.node [])]),(12028,.node []),(13790,.node []),(13820,.node []),(14238,.node []),(14268,.node []),(14814,.node []),(14841,.node []),(14844,.node []),(15582,.node []),(15606,.node []),(15610,.node []),(15612,.node []),(15710,.node []),(15725,.node []),(15733,.node []),(15734,.node []),(15737,.node []),(15738,.node []),(15740,.node []),(15774,.node []),(15804,.node []),(15822,.node []),(15830,.node []),(15834,.node []),(15836,.node []),(15852,.node []),(15860,.node []),(15864,.node []),(16054,.node []),(16060,.node [])]
theorem cert19 : Quick74.tested word19 [16240, 11182, 7389, 13747, 15179, 14023, 3647, 511] 66 tree19 = true := by decide +kernel
end Review73
#print axioms Review73.cert19
