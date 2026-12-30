module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_1 : Pool := [[21,26,38,41,69,74],[21,26,38,41,69,74,97],[21,26,38,41,69,82],[21,26,38,41,69,82,100],[21,26,38,41,69,82,104]]
noncomputable def out48_0_1 : Pool := ((raw48Group0001.drop 196).take 188) ++ ((raw48Group0002.drop 0).take 246)
theorem checked48_0_1 : indexed48 find48_0 [3,12,48] pSet0 px0_1 = out48_0_1 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_1 : indexed48 find48_0 [3,12,48] pSet0 px0_1 ⊆ raw48 := by
  rw [checked48_0_1]
  exact (List.append_subset.mpr ⟨(pick48 raw48s raw48Group0001 196 188 (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩)),(pick48 raw48s raw48Group0002 0 246 (List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩))⟩)
end Review75
