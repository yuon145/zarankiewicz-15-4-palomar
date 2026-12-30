module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_18 : Pool := [[21,42,69,82,88],[21,42,69,82,88,97],[21,42,69,82,97],[21,42,69,82,97,104],[21,42,69,82,100]]
noncomputable def out48_0_18 : Pool := ((raw48Group0045.drop 130).take 254) ++ ((raw48Group0046.drop 0).take 384) ++ ((raw48Group0047.drop 0).take 384) ++ ((raw48Group0048.drop 0).take 250)
theorem checked48_0_18 : indexed48 find48_0 [3,12,48] pSet0 px0_18 = out48_0_18 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_18 : indexed48 find48_0 [3,12,48] pSet0 px0_18 ⊆ raw48 := by
  rw [checked48_0_18]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0045 130 254 (List.mem_iff_getElem.mpr ⟨45,by decide,rfl⟩)),(pick48 raw48s raw48Group0046 0 384 (List.mem_iff_getElem.mpr ⟨46,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0047 0 384 (List.mem_iff_getElem.mpr ⟨47,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0048 0 250 (List.mem_iff_getElem.mpr ⟨48,by decide,rfl⟩))⟩)
end Review75
