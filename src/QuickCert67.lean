module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word67 : List Nat := [3, 12, 19, 37, 42, 52, 70, 88, 97, 138, 152, 176, 193, 196]
def tree67 : Cert := .node [(6142,.node []),(7159,.node []),(7166,.node []),(15287,.node []),(2046,.node []),(3063,.node [(16108,.node [])]),(3070,.node []),(5111,.node []),(5118,.node []),(5623,.node []),(5630,.node []),(5886,.node []),(6014,.node [(15271,.node []),(15797,.node [])]),(6078,.node []),(6110,.node []),(6126,.node [(15159,.node [])]),(6131,.node []),(6134,.node []),(6138,.node []),(6140,.node []),(6647,.node [(16108,.node [])]),(6654,.node []),(6903,.node [(12268,.node [])]),(6910,.node [(15797,.node [])]),(7031,.node [(14076,.node []),(15612,.node []),(16108,.node [])]),(7038,.node []),(7095,.node [(12268,.node []),(15612,.node [])]),(7102,.node []),(7127,.node [(12268,.node []),(15612,.node [])]),(7134,.node [(15612,.node [])]),(7143,.node [(15612,.node [])]),(7150,.node []),(7155,.node [(12268,.node []),(16108,.node [])]),(7157,.node []),(7158,.node []),(7162,.node []),(7164,.node []),(7639,.node [(15038,.node []),(15100,.node [])]),(7646,.node [(15031,.node []),(15100,.node [])]),(7669,.node [(15038,.node [])]),(7676,.node [(15031,.node [])]),(8142,.node [(11191,.node []),(11253,.node [])]),(8172,.node [(11191,.node [])]),(10236,.node [(15031,.node []),(15159,.node []),(15271,.node []),(15283,.node [])]),(10743,.node []),(10750,.node []),(11191,.node [(14076,.node [])]),(11198,.node []),(11253,.node []),(11260,.node []),(11765,.node []),(11772,.node []),(12268,.node [(13239,.node []),(15255,.node [])]),(13239,.node [(15612,.node [])]),(14076,.node [(14775,.node []),(15159,.node []),(15283,.node [])]),(14324,.node []),(14590,.node []),(14775,.node []),(14838,.node []),(15031,.node []),(15038,.node []),(15100,.node []),(15159,.node []),(15255,.node [(15612,.node [])]),(15271,.node []),(15283,.node []),(15285,.node []),(15286,.node []),(15348,.node []),(15612,.node []),(15797,.node []),(15860,.node []),(16108,.node []),(16356,.node [])]
theorem cert67 : tested word67 [12018, 15786, 8085, 14701, 13147, 14023, 3647, 511] 66 tree67 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert67
