module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word22 : List Nat := [3, 12, 19, 37, 42, 52, 69, 84, 98, 137, 152, 176, 194, 200]
def tree22 : Cert := .node [(8158,.node []),(4062,.node []),(6014,.node [(12273,.node [])]),(6078,.node []),(6110,.node [(12217,.node [])]),(6131,.node [(12156,.node []),(15996,.node []),(16060,.node []),(16236,.node [])]),(6134,.node []),(7031,.node []),(7038,.node [(12273,.node [])]),(7095,.node []),(7102,.node []),(7134,.node [(12217,.node []),(12273,.node [])]),(7155,.node [(12156,.node []),(12252,.node []),(15996,.node []),(16092,.node [])]),(7158,.node []),(7646,.node []),(7902,.node []),(8030,.node []),(8060,.node []),(8094,.node []),(8121,.node []),(8124,.node []),(8142,.node [(11191,.node [])]),(8147,.node [(15038,.node [])]),(8150,.node []),(8154,.node []),(8156,.node []),(8177,.node []),(8180,.node []),(11191,.node [(16236,.node []),(16332,.node [])]),(11198,.node []),(12156,.node []),(12217,.node []),(12220,.node []),(12252,.node []),(12273,.node []),(12276,.node []),(15038,.node []),(15278,.node []),(15996,.node []),(16060,.node []),(16092,.node []),(16116,.node []),(16236,.node []),(16300,.node []),(16332,.node []),(16356,.node [])]
theorem cert22 : tested word22 [15794, 12010, 16149, 6637, 13147, 14023, 3647, 511] 66 tree22 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert22
