module
public import Five
@[expose] public section


/-!
A weaker, composable obligation for each search node. It suffices to
rule out globally optimal completions, even inside the subtrees.
An untrusted producer can supply an improving permutation as a witness.
-/
namespace Review72
open Phase72 Z15 Deletion Z15Review71

def Blocked (n : Nat) (x : Node) : Prop :=
  ∀ zs, Optimal zs → solve (fun L => decide (L = zs)) n x = true →
    fastFinish zs = true → False

theorem block_direct (n : Nat) (x : Node) (h : solve fastFinish n x = false) :
    Blocked n x := by
  intro zs _ path out
  rw [solve,goTurbo_eq] at path h
  exact Bool.noConfusion (h.symm.trans (go_marked _ _ _ _ _ path fastFinish out).2)

theorem block_improved (n : Nat) (x : Node) (r c : List Nat)
    (pr : r.Perm (List.range x.rows.length)) (pc' : c.Perm (List.range 8))
    (less : smaller (((pick x.rows r).map (remask c)).map rowKey) (x.rows.map rowKey) = true) :
    Blocked n x := by
  rintro zs ⟨M,A,B,R,C,hr,hc,len,best,repr⟩ path out
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨U,eq⟩,_⟩ := go_marked _ _ _ _ _ path fastFinish out
  exact reject_prefix M A B R C hr hc best _ U (repr.trans eq) r c pr (by rw [len]; exact pc') less

theorem block_split (n k : Nat) (x : Node)
    (h : ∀ y ∈ frontier n k x, Blocked n y) : Blocked (n+k) x := by
  intro zs best path out
  rw [solve,goTurbo_eq,← frontier_eq,List.any_eq_true] at path
  obtain ⟨y,mem,chosen⟩ := path
  exact h y mem zs best chosen out

theorem block_children (n : Nat) (x : Node)
    (h : ∀ y ∈ children n x, Blocked n y) : Blocked (n+1) x := by
  apply block_split n 1 x
  intro y hy
  apply h y
  simpa [frontier] using hy

theorem exclude_guided (d : ∀ M, NoFour M → DeletedBound129 M)
    (blocks : ∀ x ∈ frontier 11 3 root, x.rows ∈ five → Blocked 11 x) :
    ¬ ∃ M, Small M := by
  intro ex
  obtain ⟨M,sm,ord,opt⟩ := choose_optimal ex
  have hd := d M sm.1.1
  obtain ⟨y,_,hy,_,V,ey⟩ := optimal_five M sm ord hd opt
  obtain ⟨ha,s,t,cs⟩ := ord
  obtain ⟨safe,hw⟩ := sm.1
  obtain ⟨b,lo,cols,cap⟩ := inner_limits M safe hw hd ha
  have mark := go_complete (fun L => decide (L = Z M)) (Z M) s b lo t cols
    (matrix_triples M ha safe) cap (decide_eq_true rfl)
  rw [show (Z M).length = 14 by rw [Z,List.length_map,lenErase]] at mark
  obtain ⟨x,hx,chosen⟩ := List.any_eq_true.mp
    ((frontier_eq (fun L => decide (L = Z M)) 11 3 root).trans mark)
  obtain ⟨len,ob,ol⟩ := outer_limits M hw hd ha
  have out := extend_complete (front (Z M)) (O M) cs ob ol (matrix_quads M ha safe)
    (26 + cost 8 (Z M)) (Nat.le_of_eq (outer_target M ha hw).symm)
  rw [len] at out
  have path := chosen
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨U,eq⟩,_⟩ := go_marked _ _ _ _ _ path finish out
  have listed : x.rows ∈ firstThree := first_three ▸ List.mem_map_of_mem hx
  have lx : ∀ p ∈ firstThree, p.length = 3 := by decide +kernel
  have ly : ∀ p ∈ five, p.length = 3 := by decide +kernel
  have same := List.append_inj_left (eq.symm.trans ey) ((lx _ listed).trans (ly _ hy).symm)
  exact blocks x hx (same.symm ▸ hy) (Z M) opt chosen (by rw [fastFinish_eq]; exact out)

end Review72
#print axioms Review72.exclude_guided
