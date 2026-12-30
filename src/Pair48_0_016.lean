module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_16 : Pool := [[21,42,67,76,112],[21,42,67,84],[21,42,67,84,104],[21,42,67,88]]
noncomputable def out48_0_16 : Pool := ((raw48Group0039.drop 58).take 326) ++ ((raw48Group0040.drop 0).take 384) ++ ((raw48Group0041.drop 0).take 384) ++ ((raw48Group0042.drop 0).take 34)
theorem checked48_0_16 : indexed48 find48_0 [3,12,48] pSet0 px0_16 = out48_0_16 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_16 : indexed48 find48_0 [3,12,48] pSet0 px0_16 ⊆ raw48 := by
  rw [checked48_0_16]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0039 58 326 (List.mem_iff_getElem.mpr ⟨39,by decide,rfl⟩)),(pick48 raw48s raw48Group0040 0 384 (List.mem_iff_getElem.mpr ⟨40,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0041 0 384 (List.mem_iff_getElem.mpr ⟨41,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0042 0 34 (List.mem_iff_getElem.mpr ⟨42,by decide,rfl⟩))⟩)
end Review75
