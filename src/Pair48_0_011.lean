module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_11 : Pool := [[21,26,69,98,104],[21,26,69,112],[21,26,70],[21,26,70,73],[21,26,70,73,81],[21,26,70,73,81,98],[21,26,70,73,81,98,104],[21,26,70,73,81,100]]
noncomputable def out48_0_11 : Pool := ((raw48Group0027.drop 158).take 226) ++ ((raw48Group0028.drop 0).take 384) ++ ((raw48Group0029.drop 0).take 205)
theorem checked48_0_11 : indexed48 find48_0 [3,12,48] pSet0 px0_11 = out48_0_11 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_11 : indexed48 find48_0 [3,12,48] pSet0 px0_11 ⊆ raw48 := by
  rw [checked48_0_11]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0027 158 226 (List.mem_iff_getElem.mpr ⟨27,by decide,rfl⟩)),(pick48 raw48s raw48Group0028 0 384 (List.mem_iff_getElem.mpr ⟨28,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0029 0 205 (List.mem_iff_getElem.mpr ⟨29,by decide,rfl⟩))⟩)
end Review75
