module
public import RootDef8
@[expose] public section

namespace EightB
set_option maxRecDepth 75000
set_option maxHeartbeats 12000000

def root8_2 : Nat := 7057011994614266787001394021455672227352979488547317960857508436043458230120927620602726422595126032152026526509310757196172126619634290355507431109387194728448
theorem start8_2 : start8 [896,608,536,262,69] root8_2 := by
  unfold start8
  decide +kernel

end EightB
#print axioms EightB.start8_2
