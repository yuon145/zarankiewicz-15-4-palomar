module
public import Cuts4
public import Relabel73
public import Force73
@[expose] public section


/-! A marked path under a fourth-row child can be lifted back to root.
The proof works with the actual search state, not a projection of the
row list to an arbitrary, possibly inconsistent Node. -/
namespace Phase73
open Phase72 Review72 Z15Review71

theorem to_root (x y : Node) (hx : x ∈ frontier 11 3 root) (hy : y ∈ children 10 x)
    (done : List Nat → Bool) (h : solve done 10 y = true) :
    go done 14 [] rowPool 40 = true := by
  have step : y ∈ frontier 10 1 x := by simpa [frontier] using hy
  have p := (frontier_eq done 10 1 x).symm.trans (List.any_eq_true.mpr ⟨y,step,h⟩)
  have q : solve done 11 x = true := by rw [solve,goTurbo_eq]; exact p
  exact (frontier_eq done 11 3 root).symm.trans (List.any_eq_true.mpr ⟨x,hx,q⟩)

-- The only possible key <= key(41) after [3,5,25] is key(41).
-- This checks a single byte, retaining all repeated-mask possibilities.
set_option maxHeartbeats 2000000 in
theorem only41 : ∀ d : Fin 256, rowKey 25 ≤ rowKey d.val → rowKey d.val ≤ rowKey 41 →
    5 ≤ pc 8 (3 ||| 5 ||| d.val) → 5 ≤ pc 8 (3 ||| 25 ||| d.val) →
    5 ≤ pc 8 (5 ||| 25 ||| d.val) → d.val = 41 := by decide +kernel

theorem fourth_forced (z : List Nat) (d : Nat) (U : List Nat)
    (hz : z = 3 :: 5 :: 25 :: d :: U) (opt : Optimal z)
    (h : go (fun L => decide (L = z)) 14 [] rowPool 40 = true) : d = 41 := by
  obtain ⟨m,n,S,p,hm,hn⟩ := force_pair z d U hz h
  obtain ⟨_,s,bd,_,_,tr⟩ := from_root z h
  subst z
  have hi := prefer_41 d m n U S opt p hm hn
  have lo := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail s))).1 d List.mem_cons_self
  let r : [d].Sublist (d::U) := List.singleton_sublist.mpr List.mem_cons_self
  exact only41 ⟨d,bd d (by simp)⟩ lo hi
    (tr 3 5 d (((r.cons 25).cons_cons 5).cons_cons 3))
    (tr 3 25 d (((r.cons_cons 25).cons 5).cons_cons 3))
    (tr 5 25 d (((r.cons_cons 25).cons_cons 5).cons 3))

theorem block_except41 (x y : Node) (hx : x ∈ frontier 11 3 root)
    (hy : y ∈ children 10 x) (d : Nat) (rows : y.rows = [3,5,25,d]) (ne : d ≠ 41) :
    Blocked 10 y := by
  intro z opt path _
  have main := to_root x y hx hy _ path
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [rows] at e
  exact ne (fourth_forced z d T e opt main)

def cuts73 : List (List Nat) :=
  [[3,5,25,42],[3,5,25,56],[3,5,25,97],[3,5,25,98],[3,5,25,104],[3,5,25,224]]

theorem six_blocked (x y : Node) (hx : x ∈ frontier 11 3 root)
    (hy : y ∈ children 10 x) (h : y.rows ∈ cuts73) : Blocked 10 y := by
  have shaped : ∀ L ∈ cuts73, ∃ d, L = [3,5,25,d] ∧ d ≠ 41 := by
    intro L mem
    simp only [cuts73,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,by decide⟩
  obtain ⟨d,hd,ne⟩ := shaped _ h
  exact block_except41 x y hx hy d hd ne

theorem block_42 (x y : Node) (hx : x ∈ frontier 11 3 root)
    (hy : y ∈ children 10 x) (h : y.rows = [3,5,25,42]) : Blocked 10 y :=
  block_except41 x y hx hy 42 h (by decide)

end Phase73
