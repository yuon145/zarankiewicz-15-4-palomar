module
public import Dataterminal13s0
public import TailCert8
@[expose] public section

namespace EightB.Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024
def cert13s0 : List Cert :=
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
theorem verified13s0 : batch terminal13s0 cert13s0 = true := by decide +kernel
end EightB.Tail
