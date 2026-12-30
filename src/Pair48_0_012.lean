module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_12 : Pool := [[21,26,70,73,81,104],[21,26,70,73,97],[21,26,70,73,97,100],[21,26,70,73,112],[21,26,70,81],[21,26,70,81,88]]
noncomputable def out48_0_12 : Pool := ((raw48Group0029.drop 205).take 179) ++ ((raw48Group0030.drop 0).take 384) ++ ((raw48Group0031.drop 0).take 316)
theorem checked48_0_12 : indexed48 find48_0 [3,12,48] pSet0 px0_12 = out48_0_12 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_12 : indexed48 find48_0 [3,12,48] pSet0 px0_12 ⊆ raw48 := by
  rw [checked48_0_12]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0029 205 179 (List.mem_iff_getElem.mpr ⟨29,by decide,rfl⟩)),(pick48 raw48s raw48Group0030 0 384 (List.mem_iff_getElem.mpr ⟨30,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0031 0 316 (List.mem_iff_getElem.mpr ⟨31,by decide,rfl⟩))⟩)
end Review75
