module
public import Glue24
public import Buckets24_2
public import Words24
public import FastDecode24
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def unit2_14 : Pool := [[42,82],[42,84]]
noncomputable def got2_14 : Pool := [
]
theorem proof2_14 : join24 bucket2 [3,5,24,96] Y2 unit2_14 = got2_14 := by
  apply beq_iff_eq.mp
  decide +kernel

end Phase75
