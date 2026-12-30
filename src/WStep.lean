module
public import WValid
public import NineCanon
public import NineITable
@[expose] public section


/-!
A sound candidate filter for the 11-column projection. A set bit in
position y means the mask y has not been excluded. Comparisons of
zero-mask values permit equality at equal weight. The list hypotheses
refer to sublists of positions, so duplicate rows are never silently
removed.
-/
namespace Nine.Wide

def start : Nat := (un 1 0) &&& ((un 7 0) ^^^ ((1 <<< 2048) - 1))

def earlier (x : Nat) : Nat :=
  (un (pc x + 1) 0) ||| (un (pc x) 0 &&& ((1 <<< (x+1)) - 1))

def tripleCuts (x : Nat) : List Nat → Nat
  | [] => (1 <<< 2048) - 1
  | z::P => un 8 (x ||| z) &&& tripleCuts x P

def step (P : List Nat) (V x : Nat) : Nat :=
  V &&& un 5 x &&& earlier x &&& tripleCuts x P

theorem cut_range (a i : Nat) (h : i < a) : ((1 <<< a) - 1 : Nat).testBit i = true := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem start_ok {W : List Nat} (v : Valid W) : ∀ y ∈ W, start.testBit y = true := by
  intro y hy
  have bound := v.bd y hy
  have d := v.wt y hy
  have lo := (un_bit 1 0 y (by decide) bound).mpr (by rw [Nat.or_zero]; exact d.1)
  have hi : (un 7 0).testBit y = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have e := (un_bit 7 0 y (by decide) bound).mp bad
    rw [Nat.or_zero] at e
    omega
  rw [start,Nat.testBit_and,Nat.testBit_xor,hi,lo,cut_range _ _ bound]
  rfl

theorem earlier_ok {x y : Nat} (bx : x < 2048) (by' : y < 2048)
    (order : rowKey x ≤ rowKey y) : (earlier x).testBit y = true := by
  rw [earlier,Nat.testBit_or,Bool.or_eq_true]
  have le := rowKey_mono order
  by_cases more : pc x + 1 ≤ pc y
  · left
    exact (un_bit _ 0 y (by decide) by').mpr (by rw [Nat.or_zero]; exact more)
  · right
    have smaller : y < x+1 := by unfold rowKey at order; omega
    rw [Nat.testBit_and,cut_range _ _ smaller,Bool.and_true]
    exact (un_bit _ 0 y (by decide) by').mpr (by rw [Nat.or_zero]; exact le)

theorem tripleCuts_ok {P : List Nat} {x y : Nat} (bx : x < 2048) (by' : y < 2048)
    (bp : ∀ z ∈ P, z < 2048)
    (tr : ∀ z ∈ P, 8 ≤ pc (z ||| x ||| y)) : (tripleCuts x P).testBit y = true := by
  induction P with
  | nil => exact cut_range _ _ by'
  | cons z P ih =>
    have bz := bp z List.mem_cons_self
    have br : x ||| z < 2048 := Nat.or_lt_two_pow (n := 11) bx bz
    rw [tripleCuts,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨(un_bit _ _ _ br by').mpr ?_, ih (fun t ht => bp t (List.mem_cons_of_mem _ ht))
      (fun t ht => tr t (List.mem_cons_of_mem _ ht))⟩
    rw [Nat.or_comm y (x ||| z),Nat.or_comm x z]
    exact tr z List.mem_cons_self

theorem step_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (s : Sorted (P ++ x::T))
    (prev : ∀ y ∈ x::T, V.testBit y = true) :
    ∀ y ∈ T, (step P V x).testBit y = true := by
  intro y hy
  have y0 := List.mem_cons_of_mem x hy
  have bx := v.bd x (List.mem_append_right P List.mem_cons_self)
  have by' := v.bd y (List.mem_append_right P y0)
  have sub : [x,y].Sublist (x::T) := (List.singleton_sublist.mpr hy).cons_cons x
  have pair := v.pair x y (sub.trans (List.sublist_append_right P _))
  have order := (List.pairwise_cons.mp (List.pairwise_append.mp s).2.1).1 y hy
  rw [step,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,prev _ y0,
    earlier_ok bx by' order]
  have next := (un_bit 5 x y bx by').mpr (by rw [Nat.or_comm]; exact pair)
  rw [next,Bool.true_and,Bool.true_and,Bool.true_and]
  apply tripleCuts_ok bx by' (fun z hz => v.bd z (List.mem_append_left _ hz))
  intro z hz
  exact v.triple z x y ((List.singleton_sublist.mpr hz).append sub)

theorem cost_lower (T : List Nat) (k : Nat) (bound : ∀ y ∈ T, k ≤ pc y) :
    T.length * k ≤ cost T := by
  induction T with
  | nil => simp [cost]
  | cons y T ih =>
    have le := bound y List.mem_cons_self
    have tail := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons,Nat.succ_mul,cost,List.map_cons,List.sum_cons]
    unfold cost at tail
    omega

theorem budget_ok {P T : List Nat} {x : Nat}
    (v : Valid (P ++ x::T)) (s : Sorted (P ++ x::T)) :
    cost P + (14-P.length) * pc x ≤ 60 := by
  have lo := cost_lower (x::T) (pc x) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact Nat.le_refl _
    · exact rowKey_mono ((List.pairwise_cons.mp (List.pairwise_append.mp s).2.1).1 y h))
  have len := v.len
  rw [List.length_append] at len
  have eq : 14 - P.length = (x::T).length := by omega
  have le := v.sum
  rw [cost,List.map_append,List.sum_append] at le
  rw [eq]
  exact Nat.le_trans (Nat.add_le_add_left lo _) le

end Nine.Wide
#print axioms Nine.Wide.start_ok
#print axioms Nine.Wide.step_ok
#print axioms Nine.Wide.budget_ok
