module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_2 : Pool := [[21,26,38,41,69,97],[21,26,38,67],[21,26,38,67,76],[21,26,38,67,76,112],[21,26,38,67,84],[21,26,38,67,84,104]]
noncomputable def out48_0_2 : Pool := ((raw48Group0002.drop 246).take 138) ++ ((raw48Group0003.drop 0).take 384) ++ ((raw48Group0004.drop 0).take 384) ++ ((raw48Group0005.drop 0).take 249)
theorem checked48_0_2 : indexed48 find48_0 [3,12,48] pSet0 px0_2 = out48_0_2 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_2 : indexed48 find48_0 [3,12,48] pSet0 px0_2 ⊆ raw48 := by
  rw [checked48_0_2]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0002 246 138 (List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩)),(pick48 raw48s raw48Group0003 0 384 (List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0004 0 384 (List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0005 0 249 (List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩))⟩)
end Review75
