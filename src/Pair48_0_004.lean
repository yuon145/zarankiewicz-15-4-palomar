module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_4 : Pool := [[21,26,38,69,74,97],[21,26,38,69,74,97,104],[21,26,38,69,74,98],[21,26,38,69,82],[21,26,38,69,82,97]]
noncomputable def out48_0_4 : Pool := ((raw48Group0008.drop 195).take 189) ++ ((raw48Group0009.drop 0).take 384) ++ ((raw48Group0010.drop 0).take 150)
theorem checked48_0_4 : indexed48 find48_0 [3,12,48] pSet0 px0_4 = out48_0_4 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_4 : indexed48 find48_0 [3,12,48] pSet0 px0_4 ⊆ raw48 := by
  rw [checked48_0_4]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0008 195 189 (List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩)),(pick48 raw48s raw48Group0009 0 384 (List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0010 0 150 (List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩))⟩)
end Review75
