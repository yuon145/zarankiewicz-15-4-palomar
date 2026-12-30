module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_13 : Pool := [[21,26,70,81,88,98],[21,26,70,81,98],[21,26,70,81,98,104],[21,26,70,81,100],[21,26,70,81,104],[21,26,70,82],[21,26,70,82,97]]
noncomputable def out48_0_13 : Pool := ((raw48Group0031.drop 316).take 68) ++ ((raw48Group0032.drop 0).take 384) ++ ((raw48Group0033.drop 0).take 384) ++ ((raw48Group0034.drop 0).take 49)
theorem checked48_0_13 : indexed48 find48_0 [3,12,48] pSet0 px0_13 = out48_0_13 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_13 : indexed48 find48_0 [3,12,48] pSet0 px0_13 ⊆ raw48 := by
  rw [checked48_0_13]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0031 316 68 (List.mem_iff_getElem.mpr ⟨31,by decide,rfl⟩)),(pick48 raw48s raw48Group0032 0 384 (List.mem_iff_getElem.mpr ⟨32,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0033 0 384 (List.mem_iff_getElem.mpr ⟨33,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0034 0 49 (List.mem_iff_getElem.mpr ⟨34,by decide,rfl⟩))⟩)
end Review75
