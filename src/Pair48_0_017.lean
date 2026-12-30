module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_17 : Pool := [[21,42,67,88,100],[21,42,69],[21,42,69,74],[21,42,69,74,82],[21,42,69,74,82,97],[21,42,69,74,82,100],[21,42,69,82]]
noncomputable def out48_0_17 : Pool := ((raw48Group0042.drop 34).take 350) ++ ((raw48Group0043.drop 0).take 384) ++ ((raw48Group0044.drop 0).take 384) ++ ((raw48Group0045.drop 0).take 130)
theorem checked48_0_17 : indexed48 find48_0 [3,12,48] pSet0 px0_17 = out48_0_17 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_17 : indexed48 find48_0 [3,12,48] pSet0 px0_17 ⊆ raw48 := by
  rw [checked48_0_17]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0042 34 350 (List.mem_iff_getElem.mpr ⟨42,by decide,rfl⟩)),(pick48 raw48s raw48Group0043 0 384 (List.mem_iff_getElem.mpr ⟨43,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0044 0 384 (List.mem_iff_getElem.mpr ⟨44,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0045 0 130 (List.mem_iff_getElem.mpr ⟨45,by decide,rfl⟩))⟩)
end Review75
