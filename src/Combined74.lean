module
public import Close19
public import FastClose25
public import Remaining
@[expose] public section


namespace Phase74
open Phase72 Phase73 Review72 Review73 Scope73

theorem previous_iff_three : PreviousJobs ↔ Remaining74 :=
  previous_iff_others.trans others_iff

def leftRows74 := fromOthers.filter (fun p => p.take 3 != [3,12,19])

theorem tally74 : leftRows74.length = 24 ∧ leftRows74.Nodup ∧
    (leftRows74.filter (fun p => p.take 3 == [3,5,24])).length = 9 ∧
    (leftRows74.filter (fun p => p.take 3 == [3,12,21])).length = 10 ∧
    (leftRows74.filter (fun p => p.take 3 == [3,12,48])).length = 5 ∧
    (∀ p ∈ leftRows74, p.take 3 ∈ threeLeft) := by
  unfold leftRows74
  rw [residual_eq.1]
  decide +kernel

end Phase74
#print axioms Phase74.previous_iff_three
#print axioms Phase74.tally74
