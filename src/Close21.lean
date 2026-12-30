module
public import Six73
public import Inner21
public import Outside21
@[expose] public section


namespace Review74
open Phase72 Phase73 Review72

theorem block21 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,21]) : Blocked 11 x :=
  block21_of_exterior Exterior21.outside21 x hx eq

theorem children21 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,21]) (y : Node) (hy : y ∈ children 10 x) :
    Blocked 10 y := by
  intro L opt path hit
  apply block21 x hx eq L opt _ hit
  exact Review73.lift_step x y 10 hy _ path

end Review74
#check @Review74.block21
#print axioms Review74.block21
#print axioms Review74.children21
