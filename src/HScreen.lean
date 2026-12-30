module
public import HStep
public import HTie
public import NineScreen
@[expose] public section


/-!
At a prefix of rows of the residual rectangle, apply the next-row budget
and the constraints from tied adjacent columns. There are no column-load
cuts. Neither restriction persists after appending a row.
-/
namespace High

def budgetScreen (P : List Nat) (V : Nat) : Nat :=
  let k := (78 - cost P) / (14 - P.length)
  if 6 ≤ k then V else V &&& (un (k+1) 0 ^^^ ((1 <<< 16384) - 1))

theorem budgetScreen_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (s : Sorted (P ++ x::T)) (b : V.testBit x = true) :
    (budgetScreen P V).testBit x = true := by
  have bx := v.bd _ (List.mem_append_right _ List.mem_cons_self)
  have len := v.len
  rw [List.length_append,List.length_cons] at len
  have le : pc x ≤ (78-cost P)/(14-P.length) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 14-P.length)).mpr
    rw [Nat.mul_comm]
    have h := budget_ok v s
    omega
  unfold budgetScreen
  dsimp only
  split
  · exact b
  · have no : (un ((78-cost P)/(14-P.length)+1) 0).testBit x = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      rw [un_bit _ 0 _ (by decide) bx,Nat.or_zero] at e
      omega
    rw [Nat.testBit_and,b,Nat.testBit_xor,no,Nine.cut_range _ _ bx]; rfl

def tieCut (j d V : Nat) : Nat :=
  if d.testBit j then V else
    V &&& ((plane j ^^^ ((1 <<< 16384) - 1)) ||| plane (j+1))

theorem tieCut_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T)) (b : V.testBit x = true)
    (j : Nat) (hj : j+1 < 14) : (tieCut j (Nine.separated P) V).testBit x = true := by
  have bx := v.bd _ (List.mem_append_right _ List.mem_cons_self)
  rw [tieCut]
  cases e : (Nine.separated P).testBit j with
  | true => exact b
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),Nat.testBit_and,b,Bool.true_and,Nat.testBit_or,
      Nat.testBit_xor,plane_bit _ _ (by omega) bx,Nine.cut_range _ _ bx,plane_bit _ _ hj bx]
    cases s : x.testBit j with
    | true => rw [tied o v j hj (Nine.same_at e) s]; rfl
    | false => rfl

def screenCols (d : Nat) : Nat → Nat → Nat
  | 0, V => V
  | j+1, V =>
    if V = 0 then 0 else
    screenCols d j (tieCut j d V)

theorem screenCols_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T)) (b : V.testBit x = true)
    (n : Nat) (hn : n ≤ 13) :
    (screenCols (Nine.separated P) n V).testBit x = true := by
  induction n generalizing V with
  | zero => exact b
  | succ j ih =>
    have ne : V ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at b; contradiction
    rw [screenCols,ite_eq_right ne]
    exact ih (tieCut_ok v o b j (by omega)) (by omega)

def screen (P : List Nat) (V : Nat) : Nat :=
  if V = 0 then 0 else
  screenCols (Nine.separated P) 13 (budgetScreen P V)

theorem screen_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T))
    (s : Sorted (P ++ x::T)) (b : V.testBit x = true) :
    (screen P V).testBit x = true := by
  have ne : V ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at b; contradiction
  rw [screen,ite_eq_right ne]
  exact screenCols_ok v o (budgetScreen_ok v s b) 13 (Nat.le_refl _)

end High
#print axioms High.budgetScreen_ok
#print axioms High.screen_ok
