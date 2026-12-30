module
public import Root8
@[expose] public section

namespace EightB

theorem rootAssembly8 (Complete : List Nat → Nat → Nat → Prop)
    (c0 : Complete [896,608,536,518] root8_0 9)
    (c1 : Complete [896,608,536,262] root8_1 9)
    (c2 : Complete [896,608,536,262,69] root8_2 7)
    (c3 : Complete [896,608,536,7] root8_3 9)
    (c4 : Complete [896,608,280,134] root8_4 9)
    (c5 : Complete [896,608,280,134,84] root8_5 7)
    (c6 : Complete [896,608,280,134,84,42] root8_6 5)
    (c7 : Complete [896,608,280,134,84,41] root8_7 5)
    (c8 : Complete [896,608,280,134,81] root8_8 7)
    (c9 : Complete [896,608,280,84] root8_9 9)
    (c10 : Complete [896,608,280,70] root8_10 9)
    (c11 : Complete [896,608,280,70,21] root8_11 7)
    (c12 : Complete [896,608,280,7] root8_12 9)
    (c13 : Complete [896,608,28,19] root8_13 9)
    (P : List Nat) (h : P ∈ tops) :
    ∃ D, start8 P D ∧ Complete P D (17-2*P.length) := by
  simp only [tops,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨root8_0, start8_0, c0⟩
  · exact ⟨root8_1, start8_1, c1⟩
  · exact ⟨root8_2, start8_2, c2⟩
  · exact ⟨root8_3, start8_3, c3⟩
  · exact ⟨root8_4, start8_4, c4⟩
  · exact ⟨root8_5, start8_5, c5⟩
  · exact ⟨root8_6, start8_6, c6⟩
  · exact ⟨root8_7, start8_7, c7⟩
  · exact ⟨root8_8, start8_8, c8⟩
  · exact ⟨root8_9, start8_9, c9⟩
  · exact ⟨root8_10, start8_10, c10⟩
  · exact ⟨root8_11, start8_11, c11⟩
  · exact ⟨root8_12, start8_12, c12⟩
  · exact ⟨root8_13, start8_13, c13⟩

end EightB
