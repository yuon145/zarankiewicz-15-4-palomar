module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_10 : Pool := [[21,26,69,82,97],[21,26,69,82,97,104],[21,26,69,82,100],[21,26,69,82,104],[21,26,69,97],[21,26,69,97,104],[21,26,69,98]]
noncomputable def out48_0_10 : Pool := ((raw48Group0024.drop 284).take 100) ++ ((raw48Group0025.drop 0).take 384) ++ ((raw48Group0026.drop 0).take 384) ++ ((raw48Group0027.drop 0).take 158)
theorem checked48_0_10 : indexed48 find48_0 [3,12,48] pSet0 px0_10 = out48_0_10 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_10 : indexed48 find48_0 [3,12,48] pSet0 px0_10 ⊆ raw48 := by
  rw [checked48_0_10]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0024 284 100 (List.mem_iff_getElem.mpr ⟨24,by decide,rfl⟩)),(pick48 raw48s raw48Group0025 0 384 (List.mem_iff_getElem.mpr ⟨25,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0026 0 384 (List.mem_iff_getElem.mpr ⟨26,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0027 0 158 (List.mem_iff_getElem.mpr ⟨27,by decide,rfl⟩))⟩)
end Review75
