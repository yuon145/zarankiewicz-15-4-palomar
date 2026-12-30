module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_8 : Pool := [[21,26,38,70,82],[21,26,38,70,82,104],[21,26,38,70,97],[21,26,38,70,97,104],[21,26,38,73],[21,26,38,73,97],[21,26,67],[21,26,67,76]]
noncomputable def out48_0_8 : Pool := ((raw48Group0018.drop 231).take 153) ++ ((raw48Group0019.drop 0).take 384) ++ ((raw48Group0020.drop 0).take 384) ++ ((raw48Group0021.drop 0).take 152)
theorem checked48_0_8 : indexed48 find48_0 [3,12,48] pSet0 px0_8 = out48_0_8 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_8 : indexed48 find48_0 [3,12,48] pSet0 px0_8 ⊆ raw48 := by
  rw [checked48_0_8]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0018 231 153 (List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩)),(pick48 raw48s raw48Group0019 0 384 (List.mem_iff_getElem.mpr ⟨19,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0020 0 384 (List.mem_iff_getElem.mpr ⟨20,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0021 0 152 (List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩))⟩)
end Review75
