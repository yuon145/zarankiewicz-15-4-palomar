module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_7 : Pool := [[21,26,38,69,104],[21,26,38,70],[21,26,38,70,73],[21,26,38,70,73,82],[21,26,38,70,73,82,97],[21,26,38,70,73,82,104],[21,26,38,70,73,97]]
noncomputable def out48_0_7 : Pool := ((raw48Group0016.drop 109).take 275) ++ ((raw48Group0017.drop 0).take 384) ++ ((raw48Group0018.drop 0).take 231)
theorem checked48_0_7 : indexed48 find48_0 [3,12,48] pSet0 px0_7 = out48_0_7 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_7 : indexed48 find48_0 [3,12,48] pSet0 px0_7 ⊆ raw48 := by
  rw [checked48_0_7]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0016 109 275 (List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩)),(pick48 raw48s raw48Group0017 0 384 (List.mem_iff_getElem.mpr ⟨17,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0018 0 231 (List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩))⟩)
end Review75
