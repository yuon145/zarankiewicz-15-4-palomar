module
public import Twelve
@[expose] public section


/-! In a potential solution, force a later mask that improves the third row
after a suitable permutation of columns. The two small finite checks examine
only 256 individual masks and are reduced by the kernel. -/
namespace Review72
open Phase72 Z15 Deletion Z15Review71 Phase72.DM

set_option maxHeartbeats 2000000 in
private theorem check26 : ∀ m : Fin 256, pc 8 m.val = 3 → 26 ≤ m.val →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) →
    m.val ∉ [41,49,73,81,97,137,145,161,193] →
    3 ≤ bit m.val 1 + bit m.val 2 + bit m.val 3 + bit m.val 4 +
        bit m.val 5 + bit m.val 6 + bit m.val 7 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check49 : ∀ m : Fin 256, pc 8 m.val = 3 → 49 ≤ m.val →
    5 ≤ pc 8 (3 ||| 12 ||| m.val) →
    m.val ∉ [67,69,70,73,74,76,131,133,134,137,138,140] →
    2 ≤ bit m.val 4 + bit m.val 5 + bit m.val 6 + bit m.val 7 := by decide +kernel

theorem tail26 (M : Mat) (sm : Small M) (ord : Ordered M) (hd : DeletedBound129 M)
    (U : List Nat) (eq : Z M = 3 :: 5 :: 26 :: U) :
    ∃ m ∈ U, m ∈ [41,49,73,81,97,137,145,161,193] := by
  obtain ⟨len,w,b,g,cap,t⟩ := rigid_tail M sm ord hd 5 26 U (by decide) (by decide) eq
  apply Classical.byContradiction
  intro no
  have miss : ∀ m ∈ 26::U, m ∉ [41,49,73,81,97,137,145,161,193] := by
    intro m hm
    rcases List.mem_cons.mp hm with e|h
    · subst m; decide
    · exact fun h' => no ⟨m,h,h'⟩
  have lo := sm_mono (L := 26::U) (f := fun _ => 3)
    (g := fun m => bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5 + bit m 6 + bit m 7)
    (fun m hm => check26 ⟨m,b m hm⟩ (w m hm) (g m hm) (t m hm) (miss m hm))
  simp only [sm_const,len,sm_add,← countCol_sum] at lo
  have := cap 1 (by decide)
  have := cap 2 (by decide)
  have := cap 3 (by decide)
  have := cap 4 (by decide)
  have := cap 5 (by decide)
  have := cap 6 (by decide)
  have := cap 7 (by decide)
  omega

theorem tail49 (M : Mat) (sm : Small M) (ord : Ordered M) (hd : DeletedBound129 M)
    (U : List Nat) (eq : Z M = 3 :: 12 :: 49 :: U) :
    ∃ m ∈ U, m ∈ [67,69,70,73,74,76,131,133,134,137,138,140] := by
  obtain ⟨len,w,b,g,cap,t⟩ := rigid_tail M sm ord hd 12 49 U (by decide) (by decide) eq
  apply Classical.byContradiction
  intro no
  have miss : ∀ m ∈ 49::U, m ∉ [67,69,70,73,74,76,131,133,134,137,138,140] := by
    intro m hm
    rcases List.mem_cons.mp hm with e|h
    · subst m; decide
    · exact fun h' => no ⟨m,h,h'⟩
  have lo := sm_mono (L := 49::U) (f := fun _ => 2)
    (g := fun m => bit m 4 + bit m 5 + bit m 6 + bit m 7)
    (fun m hm => check49 ⟨m,b m hm⟩ (w m hm) (g m hm) (t m hm) (miss m hm))
  simp only [sm_const,len,sm_add,← countCol_sum] at lo
  have := cap 4 (by decide)
  have := cap 5 (by decide)
  have := cap 6 (by decide)
  have := cap 7 (by decide)
  omega

end Review72
#print axioms Review72.tail26
#print axioms Review72.tail49
