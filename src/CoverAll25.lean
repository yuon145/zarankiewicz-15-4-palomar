module
public import GraphLive
public import ShortList
public import Bridge25
@[expose] public section


namespace Review73
open Phase72 Phase73 Review72

theorem covered25 : Covered25 := by
  intro U opt path
  exact shortlist _ (graph1216_mem U path) opt (graph_counts (41::50::U) path).tr

theorem last25_of_listed (outside : ∀ L ∈ listed, fastFinish L = false) : Last25 :=
  last25_of_coverage covered25 outside

end Review73
#print axioms Review73.covered25
#print axioms Review73.last25_of_listed
