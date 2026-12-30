module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word32 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 100, 140, 146, 148, 161, 224]
def tree32 : Cert := .node [(8188,.node []),(4089,.node []),(4092,.node []),(6134,.node [(15725,.node []),(15821,.node []),(16173,.node []),(16269,.node [])]),(6140,.node []),(7161,.node [(15486,.node [])]),(7164,.node []),(7422,.node []),(7614,.node []),(7670,.node [(16173,.node [])]),(7676,.node []),(7932,.node []),(8045,.node []),(8060,.node [(11195,.node [])]),(8124,.node []),(8141,.node [(11195,.node [])]),(8156,.node []),(8169,.node []),(8172,.node []),(8178,.node []),(8180,.node []),(8184,.node []),(11195,.node [(15486,.node []),(15598,.node []),(15996,.node []),(16077,.node [])]),(14590,.node []),(14841,.node []),(14844,.node []),(15097,.node []),(15100,.node []),(15289,.node []),(15292,.node []),(15486,.node []),(15598,.node []),(15725,.node []),(15740,.node []),(15821,.node []),(15849,.node []),(15852,.node []),(15981,.node []),(15996,.node []),(16077,.node []),(16105,.node []),(16108,.node []),(16173,.node []),(16188,.node []),(16269,.node []),(16297,.node []),(16300,.node [])]
theorem cert32 : Quick74.tested word32 [12272, 15182, 13501, 15763, 13163, 3815, 7711, 511] 66 tree32 = true := by decide +kernel
end Review73
#print axioms Review73.cert32
