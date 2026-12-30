module
public import Buckets21
public import TailsList21
@[expose] public section

namespace Review74
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem chkJoin6 : (tail8 ++ tail9 ++ tail10 ++ tail11).all holds21 = true := by decide +kernel
end Review74
#print axioms Review74.chkJoin6
