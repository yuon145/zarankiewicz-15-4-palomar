module
public import Glue3Part000
public import Glue3Part001
public import Glue3Part002
public import Glue3Part003
public import Glue3Part004
public import Glue3Part005
public import Glue3Part006
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
noncomputable def families3 : Pool := got3_0 ++ got3_1 ++ got3_2 ++ got3_3 ++ got3_4 ++ got3_5 ++ got3_6
theorem link3 : join24 bucket3 [3,5,24,40,192] Y3 X3 = families3 := by
  have part : X3 = unit3_0 ++ unit3_1 ++ unit3_2 ++ unit3_3 ++ unit3_4 ++ unit3_5 ++ unit3_6 := by rfl
  rw [part]
  simp only [families3,join_append,proof3_0,proof3_1,proof3_2,proof3_3,proof3_4,proof3_5,proof3_6]

end Phase75
