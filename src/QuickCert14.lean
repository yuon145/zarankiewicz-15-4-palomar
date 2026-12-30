module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word14 : List Nat := [3, 12, 19, 37, 42, 52, 69, 74, 112, 137, 148, 162, 200, 208]
def tree14 : Cert := .node [(12030,.node []),(12254,.node []),(3838,.node [(14173,.node [])]),(4030,.node [(14173,.node [])]),(4062,.node [(14711,.node [])]),(4086,.node [(12237,.node []),(14076,.node []),(14173,.node []),(15709,.node []),(15821,.node []),(16205,.node []),(16332,.node [])]),(6078,.node [(12237,.node []),(14173,.node []),(15709,.node []),(15821,.node []),(16205,.node []),(16220,.node [])]),(7543,.node [(10206,.node []),(11230,.node []),(12238,.node []),(12252,.node []),(14076,.node []),(14300,.node []),(16332,.node [])]),(7998,.node [(10205,.node []),(13789,.node []),(14173,.node []),(14300,.node [])]),(8110,.node [(10205,.node []),(13789,.node []),(14173,.node [])]),(9982,.node []),(10205,.node [(15166,.node [])]),(10206,.node [(14711,.node [])]),(11006,.node [(14173,.node []),(15709,.node []),(15821,.node []),(16205,.node [])]),(11198,.node [(14173,.node [])]),(11230,.node []),(11254,.node [(14173,.node [])]),(11518,.node []),(11741,.node []),(11742,.node []),(11902,.node []),(11966,.node [(13789,.node []),(14173,.node [])]),(11998,.node [(14711,.node [])]),(12014,.node [(14711,.node [])]),(12022,.node []),(12026,.node []),(12028,.node [(14711,.node [])]),(12111,.node [(13246,.node [])]),(12126,.node []),(12175,.node []),(12190,.node []),(12237,.node []),(12238,.node []),(12246,.node []),(12250,.node []),(12252,.node []),(13246,.node []),(13789,.node []),(14076,.node [(14711,.node [])]),(14173,.node []),(14300,.node []),(14711,.node [(16108,.node [])]),(15166,.node []),(15278,.node []),(15709,.node []),(15821,.node []),(15996,.node []),(16108,.node []),(16205,.node []),(16220,.node []),(16332,.node [])]
theorem cert14 : tested word14 [15794, 14186, 15253, 11629, 6875, 14023, 3647, 511] 66 tree14 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert14
