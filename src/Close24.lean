module
public import JoinCover24
public import Screen24
public import Outside24
public import Six73
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72

theorem covered24 (T : List Nat) (opt : Optimal (3::5::24::T))
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    3::5::24::T ∈ listed24 := by
  obtain ⟨_,_,_,_,_,tr⟩ := from_root _ h
  exact screen24 _ (raw_cover T opt h) tr opt

theorem block24 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,5,24]) : Blocked 11 x := by
  intro L opt path hit
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact Bool.false_ne_true ((outside24 _ (covered24 T opt h)).symm.trans hit)

theorem children24 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,5,24]) (y : Node) (hy : y ∈ children 10 x) :
    Blocked 10 y := by
  intro L opt path hit
  exact block24 x hx eq L opt (Review73.lift_step x y 10 hy _ path) hit

end Phase75
#check @Phase75.block24
#print axioms Phase75.covered24
#print axioms Phase75.block24
#print axioms Phase75.children24
