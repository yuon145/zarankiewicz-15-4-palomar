module
public import First
public import NoDouble
@[expose] public section


/-! A second reduction. It requires only 14 classes of prefixes. It does not
assume that arbitrary partial lists can be turned back into valid matrices. -/
namespace Phase72
open Z15 Deletion Z15Review71

theorem go_marked (U : List Nat) (n : Nat) (P pool : List Nat) (left : Nat)
    (h : go (fun L => decide (L = U)) n P pool left = true) (done : List Nat → Bool)
    (ok : done U = true) :
    (∃ T, U = P ++ T) ∧ go done n P pool left = true := by
  induction n generalizing P pool left with
  | zero =>
    rw [go,decide_eq_true_eq] at h
    subst P
    exact ⟨⟨[],(List.append_nil _).symm⟩,ok⟩
  | succ n ih =>
    rw [go,List.any_eq_true] at h
    obtain ⟨m,mem,hit⟩ := h
    obtain ⟨guard,step⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨⟨T,eq⟩,succ⟩ := ih _ _ _ step
    refine ⟨⟨m::T,by simpa only [List.append_assoc,List.singleton_append] using eq⟩,?_⟩
    rw [go,List.any_eq_true]
    exact ⟨m,mem,Bool.and_eq_true_iff.mpr ⟨guard,succ⟩⟩

theorem ordered_prefix (M : Mat) (sm : Small M) (ord : Ordered M) (hd : DeletedBound129 M) :
    ∃ x ∈ frontier 11 3 root, x.rows ∈ firstThree.tail ∧ solve fastFinish 11 x = true ∧
      ∃ rest, Z M = x.rows ++ rest := by
  obtain ⟨ha,s,t,cs⟩ := ord
  obtain ⟨safe,hw⟩ := sm.1
  obtain ⟨b,lo,cols,cap⟩ := inner_limits M safe hw hd ha
  have marked := go_complete (fun L => decide (L = Z M)) (Z M) s b lo t cols
    (matrix_triples M ha safe) cap (decide_eq_true rfl)
  rw [show (Z M).length = 14 by rw [Z,List.length_map,lenErase]] at marked
  have e := frontier_eq (fun L => decide (L = Z M)) 11 3 root
  have hit := e.trans marked
  obtain ⟨x,hx,chosen⟩ := List.any_eq_true.mp hit
  rw [solve,goTurbo_eq] at chosen
  obtain ⟨len,ob,ol⟩ := outer_limits M hw hd ha
  have out := extend_complete (front (Z M)) (O M) cs ob ol (matrix_quads M ha safe)
    (26 + cost 8 (Z M)) (Nat.le_of_eq (outer_target M ha hw).symm)
  rw [len] at out
  obtain ⟨⟨T,eq⟩,sol⟩ := go_marked _ _ _ _ _ chosen finish out
  refine ⟨x,hx,?_,(by rw [solve,goTurbo_eq,fastFinish_eq]; exact sol),T,eq⟩
  have listed : x.rows ∈ firstThree := first_three ▸ List.mem_map_of_mem hx
  have cases : x.rows = [3,3,28] ∨ x.rows ∈ firstThree.tail :=
    List.mem_cons.mp (show x.rows ∈ [3,3,28] :: firstThree.tail from listed)
  rcases cases with bad|good
  · rw [bad] at eq
    exact False.elim (ordered_no_double_three M sm ⟨ha,s,t,cs⟩ hd (28::T) eq)
  · exact good

theorem exclude_of_fourteen (d : ∀ M, NoFour M → DeletedBound129 M)
    (jobs : ∀ p ∈ firstThree.tail, ∀ x ∈ frontier 11 3 root,
      x.rows = p → solve fastFinish 11 x = false) : ¬ ∃ M, Small M := by
  intro h
  obtain ⟨M,sm,ord⟩ := ordered_iff.mp h
  obtain ⟨x,hx,p,ok,_⟩ := ordered_prefix M sm ord (d M sm.1.1)
  exact Bool.noConfusion ((jobs x.rows p x hx rfl).symm.trans ok)

end Phase72
