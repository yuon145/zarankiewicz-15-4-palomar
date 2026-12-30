module
public import Guided
public import Witness73
@[expose] public section


/-! A certificate on two *later* masks can move both to the front.
Use permutation of lists, with multiplicities, to move the underlying
row positions. No uniqueness of row masks is assumed. -/
namespace Phase73
open Review72 Phase72 Z15 Deletion Z15Review71

theorem lift_perm {α β : Type} [DecidableEq α] (f : α → β) (R : List α) (L : List β)
    (p : L.Perm (R.map f)) : ∃ R' : List α, R'.Perm R ∧ R'.map f = L := by
  induction L generalizing R with
  | nil =>
    have e := List.eq_nil_of_map_eq_nil p.nil_eq.symm
    subst R
    exact ⟨[],.refl _,rfl⟩
  | cons x L ih =>
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    have h := List.perm_cons_erase hi
    have pe := p.trans (h.map f)
    rw [List.map_cons,ei] at pe
    obtain ⟨A,q,e⟩ := ih _ pe.cons_inv
    exact ⟨i::A,(q.cons i).trans h.symm,by rw [List.map_cons,e,ei]⟩

theorem optimal_relabel (zs W J : List Nat) (opt : Optimal zs)
    (p : W.Perm zs) (j : J.Perm (List.range 8)) :
    smaller ((W.map (remask J)).map rowKey) (zs.map rowKey) ≠ true := by
  obtain ⟨M,A,B,R,C,hr,hc,len,best,repr⟩ := opt
  subst zs
  obtain ⟨S,hs,e⟩ := lift_perm (innerMask M C) R W p
  have pj : J.Perm (List.range C.length) := by rw [len]; exact j
  have alt : S.map (keyAt M (pick C J)) = (W.map (remask J)).map rowKey := by
    rw [← e,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    unfold keyAt innerMask
    simp only [Function.comp_apply]
    rw [pack_pick _ C J (fun i hi => List.mem_range.mp (pj.mem_iff.mp hi))]
  intro bad
  obtain ⟨P,x,T,y,U,hx,hy,lt⟩ := smaller_split _ _ bad
  apply Nat.not_le_of_gt lt
  apply best P x T y U
  · rw [List.map_map] at hx
    exact hx
  · exact ⟨S,pick C J,hs.trans hr,(pick_perm C J pj).trans hc,(alt.trans hy).symm⟩

theorem reject_pair (d a b : Nat) (U V : List Nat)
    (opt : Optimal (3::5::25::d::U)) (h : (a :: b :: V).Perm (25 :: d :: U))
    (lt : rowKey 41 < rowKey d) (better : BetterPair a b) : False := by
  obtain ⟨J,j,h3,h5,ha,hb⟩ := better
  have low : rowKey (remask J b) < rowKey d := by
    rcases hb with e | e
    · rw [e]; exact Nat.lt_trans (by decide : rowKey 25 < rowKey 41) lt
    · rw [e]; exact lt
  apply optimal_relabel _ _ J opt ((h.cons 5).cons 3) j
  simp only [List.map_cons,h3,h5,ha,smaller,decide_eq_true low]
  simp

theorem prefer_41 (d m n : Nat) (U S : List Nat)
    (opt : Optimal (3::5::25::d::U)) (p : (m::n::S).Perm (d::U))
    (hm : m ∈ [25,41,49,73,81,97,137,145,161,193])
    (hn : n ∈ [25,41,49,73,81,97,137,145,161,193]) :
    rowKey d ≤ rowKey 41 := by
  apply Nat.le_of_not_gt
  intro lt
  rcases witnesses m n hm hn with first | second | both
  · exact reject_pair _ _ _ _ _ opt (p.cons 25) lt first
  · exact reject_pair _ _ _ _ _ opt (((List.Perm.swap m n S).trans p).cons 25) lt second
  · have perm : (m::n::25::S).Perm (25::d::U) :=
      ((List.Perm.swap 25 n S).cons m).trans ((List.Perm.swap 25 m _).trans (p.cons 25))
    exact reject_pair _ _ _ _ _ opt perm lt both

end Phase73
