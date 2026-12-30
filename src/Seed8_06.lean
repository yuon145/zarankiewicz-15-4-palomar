module
public import RootDef8
@[expose] public section

namespace EightB
set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

def root8_6 : Nat := 7139389566535834103581176831044648945960212712149037625770242014640861214015186518480808224616561597910167505994882236770098167668013975224359233915500315541504
theorem start8_6 : start8 [896,608,280,134,84,42] root8_6 := by
  unfold start8
  decide +kernel

end EightB
#print axioms EightB.start8_6
