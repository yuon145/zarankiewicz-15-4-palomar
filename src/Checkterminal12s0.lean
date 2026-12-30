module
public import Dataterminal12s0
public import TailCert8
@[expose] public section

namespace EightB.Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024
def cert12s0 : List Cert :=
 [.node [],
  .node [],
  .node [],
  .node [],
  .node [],
  lastRows [789, 787],
  .node [],
  .node []]
theorem verified12s0 : batch terminal12s0 cert12s0 = true := by decide +kernel
end EightB.Tail
