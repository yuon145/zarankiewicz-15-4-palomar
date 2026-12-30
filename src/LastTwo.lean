module
public import NoDouble
@[expose] public section


/-! Two exclusions for the remaining twelve rows. Only the elementary
predicates of one eight-bit mask are decided by kernel reduction.
The counting arguments are uniform over lists, including repetitions. -/
namespace Phase72
open Z15Review71 DM

private theorem high112 : ∀ m : Fin 256, pc 8 m.val = 3 → 112 ≤ m.val →
    1 ≤ bit m.val 6 + bit m.val 7 := by decide +kernel

private theorem high56 : ∀ m : Fin 256, pc 8 m.val = 3 → 56 ≤ m.val →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) →
    3 ≤ bit m.val 3 + bit m.val 4 + bit m.val 5 +
      2 * (bit m.val 6 + bit m.val 7) := by decide +kernel

theorem no112 (T : List Nat) (len : T.length = 12) (weights : ∀ m ∈ T, pc 8 m = 3)
    (bound : ∀ m ∈ T, m < 256) (ge : ∀ m ∈ T, 112 ≤ m)
    (cap : ∀ k, k < 8 → countCol T k ≤ 5) : False := by
  have lo := sm_mono (L := T) (f := fun _ => 1) (g := fun m => bit m 6 + bit m 7)
    (fun m hm => high112 ⟨m,bound m hm⟩ (weights m hm) (ge m hm))
  rw [sm_const,len,sm_add,← countCol_sum,← countCol_sum] at lo
  have := cap 6 (by decide)
  have := cap 7 (by decide)
  omega

theorem no56 (T : List Nat) (len : T.length = 12) (weights : ∀ m ∈ T, pc 8 m = 3)
    (bound : ∀ m ∈ T, m < 256) (ge : ∀ m ∈ T, 56 ≤ m)
    (cap : ∀ k, k < 8 → countCol T k ≤ 5)
    (trip : ∀ m ∈ T, 5 ≤ pc 8 (3 ||| 5 ||| m)) : False := by
  have lo := sm_mono (L := T) (f := fun _ => 3)
    (g := fun m => bit m 3 + bit m 4 + bit m 5 + 2 * (bit m 6 + bit m 7))
    (fun m hm => high56 ⟨m,bound m hm⟩ (weights m hm) (ge m hm) (trip m hm))
  simp only [sm_const,len,sm_add,sm_mul,← countCol_sum] at lo
  have := cap 3 (by decide)
  have := cap 4 (by decide)
  have := cap 5 (by decide)
  have := cap 6 (by decide)
  have := cap 7 (by decide)
  omega

end Phase72
