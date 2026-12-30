module
public import Inner48
public import Outside48
public import Six73
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72

theorem block48 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,48]) : Blocked 11 x := by
  intro L opt path hit
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact Bool.false_ne_true ((Exterior48.outside48 _ (covered48 T opt h)).symm.trans hit)

theorem children48 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,48]) (y : Node) (hy : y ∈ children 10 x) :
    Blocked 10 y := by
  intro L opt path hit
  exact block48 x hx eq L opt (Review73.lift_step x y 10 hy _ path) hit

end Review75
#check @Review75.block48
#print axioms Review75.covered48
#print axioms Review75.block48
#print axioms Review75.children48
