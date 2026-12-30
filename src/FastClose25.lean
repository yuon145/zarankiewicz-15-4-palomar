module
public import CoverAll25
public import Fast25All
@[expose] public section


namespace Review73
open Phase72 Phase73 Review72 Scope73

theorem last25 : Phase73.Last25 := last25_of_listed listed_finish

theorem closed_six : Case6 52 ∧ Case6 74 ∧ Case6 76 :=
  last25_iff_three.mp last25

theorem all_twenty (z : Node) (hz : z ∈ actual41) : Blocked 9 z := by
  by_cases eq : z.rows = [3,5,25,41,50]
  · exact last25 z hz eq
  · exact nineteen_blocked z hz eq

theorem all25_children (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,5,25]) (y : Node) (hy : y ∈ children 10 x)
    (h : y.rows ∉ cuts4) : Blocked 10 y :=
  block25_child last25 x hx eq y hy h

theorem block25 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,5,25]) : Blocked 11 x := by
  apply block_children 10 x
  intro y hy
  by_cases h : y.rows ∈ cuts4
  · exact block_four 10 y h
  · exact all25_children x hx eq y hy h

theorem previous_iff_others : PreviousJobs ↔ Others :=
  previous_jobs_iff.trans ⟨And.left,fun rest => ⟨rest,last25⟩⟩

end Review73
#check @Review73.last25
#print Phase73.Last25
#print Review72.Blocked
#print axioms Review73.last25
#print axioms Review73.closed_six
#print axioms Review73.all_twenty
#print axioms Review73.all25_children
#print axioms Review73.previous_iff_others
#print axioms Review73.block25
