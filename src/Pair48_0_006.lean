module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_6 : Pool := [[21,26,38,69,88,98],[21,26,38,69,97],[21,26,38,69,97,104],[21,26,38,69,100]]
noncomputable def out48_0_6 : Pool := ((raw48Group0013.drop 144).take 240) ++ ((raw48Group0014.drop 0).take 384) ++ ((raw48Group0015.drop 0).take 384) ++ ((raw48Group0016.drop 0).take 109)
theorem checked48_0_6 : indexed48 find48_0 [3,12,48] pSet0 px0_6 = out48_0_6 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_6 : indexed48 find48_0 [3,12,48] pSet0 px0_6 ⊆ raw48 := by
  rw [checked48_0_6]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0013 144 240 (List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩)),(pick48 raw48s raw48Group0014 0 384 (List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0015 0 384 (List.mem_iff_getElem.mpr ⟨15,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0016 0 109 (List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩))⟩)
end Review75
