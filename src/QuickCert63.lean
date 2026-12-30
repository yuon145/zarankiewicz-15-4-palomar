module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word63 : List Nat := [3, 12, 19, 37, 42, 52, 70, 84, 104, 137, 152, 161, 194, 208]
def tree63 : Cert := .node [(8188,.node []),(12284,.node []),(16252,.node []),(16316,.node []),(4092,.node []),(5886,.node [(15737,.node []),(15801,.node [])]),(6137,.node [(15486,.node []),(15726,.node []),(15990,.node []),(16230,.node [])]),(6140,.node [(15723,.node []),(16227,.node [])]),(7164,.node [(14187,.node [])]),(7422,.node [(14201,.node []),(14265,.node [])]),(7673,.node [(13950,.node []),(14190,.node []),(15990,.node []),(16230,.node [])]),(7676,.node [(14187,.node []),(16227,.node []),(16230,.node [])]),(7926,.node [(14201,.node []),(14265,.node []),(15737,.node []),(15801,.node [])]),(7932,.node []),(8060,.node []),(8124,.node []),(8156,.node [(14187,.node [])]),(8169,.node []),(8172,.node []),(8180,.node [(14187,.node []),(15723,.node []),(15726,.node [])]),(8184,.node []),(10233,.node [(15486,.node []),(15990,.node [])]),(10236,.node []),(11260,.node [(14187,.node [])]),(11769,.node [(13950,.node []),(15990,.node [])]),(11772,.node []),(12028,.node []),(12156,.node []),(12220,.node []),(12252,.node []),(12265,.node []),(12268,.node []),(12276,.node []),(12280,.node []),(13950,.node []),(14142,.node []),(14187,.node [(15292,.node [])]),(14190,.node []),(14201,.node []),(14204,.node []),(14265,.node []),(14268,.node []),(15228,.node []),(15292,.node []),(15486,.node []),(15678,.node []),(15723,.node []),(15726,.node []),(15737,.node []),(15740,.node []),(15801,.node []),(15804,.node []),(15990,.node []),(15996,.node []),(16060,.node []),(16182,.node []),(16188,.node []),(16220,.node []),(16227,.node []),(16230,.node []),(16233,.node []),(16236,.node []),(16244,.node []),(16248,.node []),(16284,.node []),(16297,.node []),(16300,.node []),(16308,.node []),(16312,.node [])]
theorem cert63 : tested word63 [13810, 12202, 16149, 14573, 7003, 14023, 3647, 511] 66 tree63 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert63
