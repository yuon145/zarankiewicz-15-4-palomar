module
public import Glue2Part000
public import Glue2Part001
public import Glue2Part002
public import Glue2Part003
public import Glue2Part004
public import Glue2Part005
public import Glue2Part006
public import Glue2Part007
public import Glue2Part008
public import Glue2Part009
public import Glue2Part010
public import Glue2Part011
public import Glue2Part012
public import Glue2Part013
public import Glue2Part014
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
noncomputable def families2 : Pool := got2_0 ++ got2_1 ++ got2_2 ++ got2_3 ++ got2_4 ++ got2_5 ++ got2_6 ++ got2_7 ++ got2_8 ++ got2_9 ++ got2_10 ++ got2_11 ++ got2_12 ++ got2_13 ++ got2_14
theorem link2 : join24 bucket2 [3,5,24,96] Y2 X2 = families2 := by
  have part : X2 = unit2_0 ++ unit2_1 ++ unit2_2 ++ unit2_3 ++ unit2_4 ++ unit2_5 ++ unit2_6 ++ unit2_7 ++ unit2_8 ++ unit2_9 ++ unit2_10 ++ unit2_11 ++ unit2_12 ++ unit2_13 ++ unit2_14 := by rfl
  rw [part]
  simp only [families2,join_append,proof2_0,proof2_1,proof2_2,proof2_3,proof2_4,proof2_5,proof2_6,proof2_7,proof2_8,proof2_9,proof2_10,proof2_11,proof2_12,proof2_13,proof2_14]

end Phase75
