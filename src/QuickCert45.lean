module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word45 : List Nat := [3, 12, 19, 37, 42, 52, 70, 73, 88, 148, 161, 168, 194, 208]
def tree45 : Cert := .node [(13822,.node []),(14846,.node []),(15862,.node []),(15868,.node []),(5118,.node []),(5630,.node []),(6007,.node [(12252,.node []),(15289,.node []),(15292,.node []),(15612,.node []),(15804,.node []),(15836,.node []),(15852,.node []),(16284,.node [])]),(6110,.node [(15289,.node [])]),(6134,.node [(15289,.node []),(15849,.node [])]),(6654,.node []),(7134,.node [(15849,.node [])]),(7161,.node [(15846,.node [])]),(7164,.node []),(7670,.node []),(7676,.node []),(8150,.node [(11257,.node [])]),(8156,.node []),(8180,.node []),(9726,.node []),(10750,.node []),(11257,.node [(15606,.node [])]),(11260,.node [(15606,.node [])]),(11766,.node []),(11772,.node []),(12252,.node [(13694,.node [])]),(12276,.node [(13566,.node []),(14590,.node [])]),(12798,.node []),(13566,.node [(15289,.node [])]),(13694,.node []),(13758,.node []),(13790,.node []),(13806,.node []),(13814,.node []),(13817,.node []),(13818,.node []),(13820,.node []),(14590,.node []),(14718,.node []),(14782,.node []),(14814,.node []),(14830,.node []),(14838,.node []),(14841,.node []),(14842,.node []),(14844,.node []),(15289,.node []),(15292,.node []),(15606,.node []),(15612,.node []),(15734,.node []),(15740,.node []),(15798,.node []),(15804,.node []),(15830,.node []),(15836,.node []),(15846,.node []),(15849,.node []),(15852,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16284,.node []),(16308,.node [])]
theorem cert45 : tested word45 [15218, 12202, 15765, 13933, 7387, 13255, 3647, 511] 66 tree45 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert45
