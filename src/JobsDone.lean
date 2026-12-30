module
public import Higher48
public import Close48
public import Residual5
public import Shard
@[expose] public section

namespace Review75
open Z15 Phase72 Deletion Review72

theorem jobs5 : Phase75.Jobs5 := by
  intro p hp x hx y hy eq
  have a : p.take 3 = [3,12,48] := by
    rw [Phase75.residual5_data] at hp
    exact (by decide : ∀ v ∈ [[3,12,48,21],[3,12,48,67],[3,12,48,69],
        [3,12,48,192],[3,12,48,193]], v.take 3 = [3,12,48]) p hp
  rw [← eq,Phase74.parent74 hx hy] at a
  exact children48 x hx a y hy

theorem all_small_jobs : Scope73.PreviousJobs := Phase75.previous_iff_5.mpr jobs5

theorem exclude_small_given (d : ∀ M, NoFour M → DeletedBound129 M) :
    ¬ ∃ M, Small M := exclude_after_cuts d all_small_jobs

theorem minNine_given (d : ∀ M, NoFour M → DeletedBound129 M)
    (M : Mat) (h : Core M) : MinNine M :=
  minimum_nine_of_small d (exclude_small_given d) M h

theorem at_least_given (d : ∀ M, NoFour M → DeletedBound129 M)
    (M : Mat) (h : NoFour M) (hw : 146 ≤ weight M) : MinNine M :=
  extend_minNine (minNine_given d) M h hw

end Review75
#print axioms Review75.at_least_given
#check @Review75.jobs5
#print axioms Review75.jobs5
#print axioms Review75.all_small_jobs
#print axioms Review75.exclude_small_given
#print axioms Review75.minNine_given
