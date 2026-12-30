module
public import RootDef8
@[expose] public section

namespace EightB
set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

def root8_7 : Nat := 7029552803973744348141466418259346654483901747346744739219930599293892507166480456533674721393746381118387601718098558206345778289467649509200205153798514016256
theorem start8_7 : start8 [896,608,280,134,84,41] root8_7 := by
  unfold start8
  decide +kernel

end EightB
#print axioms EightB.start8_7
