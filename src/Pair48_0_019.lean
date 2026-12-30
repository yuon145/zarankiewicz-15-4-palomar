module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_19 : Pool := [[21,42,69,82,104],[21,42,69,97],[21,42,69,97,104],[21,42,69,98],[21,42,70],[21,42,70,73],[21,42,70,73,82],[21,42,70,73,82,88],[21,42,70,73,82,88,97],[21,42,70,73,82,97]]
noncomputable def out48_0_19 : Pool := ((raw48Group0048.drop 250).take 134) ++ ((raw48Group0049.drop 0).take 384) ++ ((raw48Group0050.drop 0).take 384) ++ ((raw48Group0051.drop 0).take 340)
theorem checked48_0_19 : indexed48 find48_0 [3,12,48] pSet0 px0_19 = out48_0_19 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_19 : indexed48 find48_0 [3,12,48] pSet0 px0_19 ⊆ raw48 := by
  rw [checked48_0_19]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0048 250 134 (List.mem_iff_getElem.mpr ⟨48,by decide,rfl⟩)),(pick48 raw48s raw48Group0049 0 384 (List.mem_iff_getElem.mpr ⟨49,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0050 0 384 (List.mem_iff_getElem.mpr ⟨50,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0051 0 340 (List.mem_iff_getElem.mpr ⟨51,by decide,rfl⟩))⟩)
end Review75
