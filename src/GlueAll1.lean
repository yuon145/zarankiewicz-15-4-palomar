module
public import Glue1Part000
public import Glue1Part001
@[expose] public section

namespace Phase75
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
noncomputable def families1 : Pool := got1_0 ++ got1_1
theorem link1 : join24 bucket1 [3,5,24,40] Y1 X1 = families1 := by
  have part : X1 = unit1_0 ++ unit1_1 := by rfl
  rw [part]
  simp only [families1,join_append,proof1_0,proof1_1]

end Phase75
