module
public import Parallel
@[expose] public section

/-! The exact remaining obligation in the standard-axiom route.
    No constant for the number of subproblems is assumed. -/
namespace Phase72
open Z15 Deletion

theorem all_jobs_iff (k n : Nat) (total : n + k = 14) :
    (∀ x ∈ frontier n k root, solve fastFinish n x = false) ↔ search = false := by
  have link : runSplit k n = search := by rw [runSplit_eq,total,runSearch_eq]
  rw [← link,runSplit,parallel_eq,List.any_eq_false]
  simp

theorem exclude_small_of_jobs (d : ∀ M, NoFour M → DeletedBound129 M)
    (k n : Nat) (total : n+k = 14)
    (jobs : ∀ x ∈ frontier n k root, solve fastFinish n x = false) :
    ¬ ∃ M, Small M :=
  exclude_small_of_deleted d ((all_jobs_iff k n total).mp jobs)

theorem minimum_nine_of_small (d : ∀ M, NoFour M → DeletedBound129 M)
    (noSmall : ¬ ∃ M, Small M) (M : Mat) (h : Core M) : MinNine M := by
  have rows (A : Mat) (c : Core A) : ∀ i, 9 ≤ row A allLines i := by
    have bd := d A c.1
    have r := (minimum_eight A c.2 bd).1
    intro i
    have ne : row A allLines i ≠ 8 := fun e =>
      noSmall ⟨A,c,(eight_pivot A c.2 bd i e).1,r,i,e⟩
    have := r i
    omega
  exact ⟨rows M h,rows (transpose M) ⟨safe_transpose M h.1,(count_transpose M).trans h.2⟩⟩

def Remaining : Prop :=
  (¬ ∃ M, Regular M 10 10) ∧
  (¬ ∃ M, Regular M 11 11) ∧
  (¬ ∃ M, Regular M 12 13) ∧
  (¬ ∃ M, Regular M 14 15)

theorem remaining_iff (noSmall : ¬ ∃ M, Small M) : Exclusions ↔ Remaining :=
  ⟨fun h => h.2,fun r => ⟨noSmall,r⟩⟩

end Phase72
