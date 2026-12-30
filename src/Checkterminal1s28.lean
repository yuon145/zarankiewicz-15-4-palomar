module
public import Dataterminal1s28
public import TailCert8
@[expose] public section

namespace EightB.Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024
def cert1s28 : List Cert :=
 [.node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node []]
theorem verified1s28 : batch terminal1s28 cert1s28 = true := by decide +kernel
end EightB.Tail
