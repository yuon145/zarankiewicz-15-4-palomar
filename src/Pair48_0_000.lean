module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_0 : Pool := [[],[21],[21,26],[21,26,38],[21,26,38,41],[21,26,38,41,67],[21,26,38,41,67,76],[21,26,38,41,67,76,112],[21,26,38,41,67,84],[21,26,38,41,67,84,104],[21,26,38,41,69]]
noncomputable def out48_0_0 : Pool := ((raw48Group0000.drop 0).take 384) ++ ((raw48Group0001.drop 0).take 196)
theorem checked48_0_0 : indexed48 find48_0 [3,12,48] pSet0 px0_0 = out48_0_0 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_0 : indexed48 find48_0 [3,12,48] pSet0 px0_0 ⊆ raw48 := by
  rw [checked48_0_0]
  exact (List.append_subset.mpr ⟨(pick48 raw48s raw48Group0000 0 384 (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩)),(pick48 raw48s raw48Group0001 0 196 (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩))⟩)
end Review75
