module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word52 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 112, 137, 148, 168, 194, 208]
def tree52 : Cert := .node [(6142,.node []),(8188,.node []),(13310,.node []),(14846,.node []),(15350,.node []),(15356,.node []),(2046,.node []),(4092,.node []),(5118,.node []),(5630,.node []),(5886,.node [(12237,.node [])]),(6007,.node [(12028,.node [(15774,.node [])]),(12252,.node []),(15100,.node []),(15292,.node []),(15324,.node []),(15774,.node []),(16060,.node []),(16284,.node [])]),(6014,.node [(16284,.node [])]),(6078,.node [(12237,.node [])]),(6110,.node []),(6126,.node []),(6134,.node [(12028,.node []),(12237,.node [])]),(6138,.node [(12237,.node [])]),(6140,.node []),(6654,.node []),(7158,.node []),(7164,.node []),(7645,.node [(14014,.node []),(15334,.node [])]),(7646,.node []),(7669,.node [(9982,.node []),(13054,.node []),(14014,.node [])]),(7673,.node [(12246,.node []),(14014,.node []),(14238,.node [])]),(7676,.node []),(7932,.node []),(8060,.node [(14238,.node [])]),(8124,.node []),(8150,.node []),(8156,.node []),(8172,.node [(15774,.node [])]),(8180,.node [(9982,.node [])]),(8184,.node []),(9214,.node []),(9982,.node []),(10205,.node [(15222,.node [])]),(10206,.node []),(10750,.node []),(11254,.node []),(11260,.node []),(11741,.node [(14014,.node []),(15094,.node []),(16060,.node [])]),(11742,.node [(16060,.node [])]),(12028,.node [(14838,.node []),(15774,.node [])]),(12237,.node [(14590,.node [])]),(12246,.node []),(12252,.node []),(12798,.node []),(13054,.node []),(13182,.node []),(13246,.node []),(13278,.node []),(13294,.node []),(13302,.node []),(13306,.node []),(13308,.node []),(14014,.node [(14841,.node [])]),(14238,.node []),(14590,.node []),(14718,.node []),(14782,.node []),(14814,.node []),(14830,.node []),(14838,.node []),(14841,.node []),(14842,.node []),(14844,.node []),(15094,.node []),(15100,.node []),(15222,.node []),(15228,.node []),(15286,.node []),(15292,.node []),(15318,.node []),(15324,.node []),(15334,.node []),(15340,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15774,.node []),(16060,.node []),(16278,.node []),(16284,.node [])]
theorem cert52 : tested word52 [15730, 12202, 15253, 13677, 6875, 14023, 3647, 511] 66 tree52 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert52
