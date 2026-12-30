module
public import Suffix24
public import Walk24
public import ScreenCore24
public import Six73
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72

/-! Empty observational cells get an independent structural proof before
    using any of the internal lists or exterior certificates. -/
theorem no_five24 (d : Nat) (hd : d ∈ [56,97,98,104,224])
    (T : List Nat) (opt : Optimal (3::5::24::d::T))
    (h : go (fun l => decide (l = 3::5::24::d::T)) 14 [] rowPool 40 = true) : False :=
  (by decide : ∀ x ∈ [56,97,98,104,224], x ∉ [40,41,42,96]) d hd (force24 d T opt h)

theorem no_child24 (d : Nat) (hd : d ∈ [56,97,98,104,224])
    (x : Node) (hx : x ∈ frontier 11 3 root) (y : Node) (hy : y ∈ children 10 x)
    (eq : y.rows = [3,5,24,d]) : Blocked 10 y := by
  intro L opt path _
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,Review73.lift_step x y 10 hy _ path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact no_five24 d hd T opt h
end Phase75
#print axioms Phase75.no_child24
