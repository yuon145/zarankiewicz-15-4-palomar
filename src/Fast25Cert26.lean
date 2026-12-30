module
public import QuickDefs
@[expose] public section

namespace Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word26 : List Nat := [3, 5, 25, 41, 50, 74, 76, 82, 84, 140, 145, 162, 164, 224]
def tree26 : Cert := .node [(7422,.node [(16297,.node [])]),(7614,.node []),(7932,.node []),(8045,.node []),(8060,.node []),(8124,.node []),(8141,.node [(15738,.node [])]),(8156,.node []),(12141,.node []),(12154,.node [(14265,.node []),(14268,.node []),(15821,.node []),(16269,.node [])]),(12156,.node [(14265,.node [])]),(12237,.node [(15738,.node [])]),(13566,.node [(16297,.node [])]),(13758,.node []),(14265,.node [(15486,.node []),(15598,.node [])]),(14268,.node []),(15486,.node []),(15598,.node []),(15678,.node []),(15725,.node []),(15738,.node []),(15740,.node []),(15790,.node []),(15821,.node []),(16173,.node []),(16188,.node []),(16269,.node []),(16297,.node []),(16300,.node [])]
theorem cert26 : Quick74.tested word26 [15344, 14158, 11453, 15763, 14955, 2023, 7711, 511] 66 tree26 = true := by decide +kernel
end Review73
#print axioms Review73.cert26
