module
public import Glue24
public import Buckets24_0
public import Words24
public import FastDecode24
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def unit0_14 : Pool := [[42,97],[42,97,104],[42,97,112],[42,98],[42,98,100],[42,98,100,112],[42,98,112],[42,100],[42,100,104],[42,100,112],[42,104],[42,112],[56],[56,97],[56,98],[56,98,100],[97],[97,104],[98],[98,100],[98,100,104],[98,104],[104]]
noncomputable def got0_14 : Pool := [
]
theorem proof0_14 : join24 bucket0 [3,5,24] Y0 unit0_14 = got0_14 := by
  apply beq_iff_eq.mp
  decide +kernel

end Phase75
