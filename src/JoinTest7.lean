module
public import Buckets21
public import TailsList21
@[expose] public section

namespace Review74
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem chkJoin7 : (tail12 ++ tail13 ++ tail14 ++ tail15 ++ tail16 ++ tail17 ++ tail18).all holds21 = true := by decide +kernel
end Review74
#print axioms Review74.chkJoin7
