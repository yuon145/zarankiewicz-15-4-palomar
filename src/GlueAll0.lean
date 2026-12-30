module
public import Glue0Part000
public import Glue0Part001
public import Glue0Part002
public import Glue0Part003
public import Glue0Part004
public import Glue0Part005
public import Glue0Part006
public import Glue0Part007
public import Glue0Part008
public import Glue0Part009
public import Glue0Part010
public import Glue0Part011
public import Glue0Part012
public import Glue0Part013
public import Glue0Part014
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
noncomputable def families0 : Pool := got0_0 ++ got0_1 ++ got0_2 ++ got0_3 ++ got0_4 ++ got0_5 ++ got0_6 ++ got0_7 ++ got0_8 ++ got0_9 ++ got0_10 ++ got0_11 ++ got0_12 ++ got0_13 ++ got0_14
theorem link0 : join24 bucket0 [3,5,24] Y0 X0 = families0 := by
  have part : X0 = unit0_0 ++ unit0_1 ++ unit0_2 ++ unit0_3 ++ unit0_4 ++ unit0_5 ++ unit0_6 ++ unit0_7 ++ unit0_8 ++ unit0_9 ++ unit0_10 ++ unit0_11 ++ unit0_12 ++ unit0_13 ++ unit0_14 := by rfl
  rw [part]
  simp only [families0,join_append,proof0_0,proof0_1,proof0_2,proof0_3,proof0_4,proof0_5,proof0_6,proof0_7,proof0_8,proof0_9,proof0_10,proof0_11,proof0_12,proof0_13,proof0_14]

end Phase75
