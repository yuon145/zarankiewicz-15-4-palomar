module
public import WValid
public import WStep
public import WTie
public import NineIFast
@[expose] public section


/-!
Position-specific filtering in the 11-column projection. A set bit of a
row mask denotes a zero in the matrix. Bounds on column deficits and
adjacent-column ties constrain the next row only. The persistent candidate
set is deliberately not updated by this function.
-/
namespace Nine.Wide

def prefixHoles (j : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (1 &&& (x >>> j)) + prefixHoles j xs

theorem prefixHoles_eq (j : Nat) (P : List Nat) : prefixHoles j P = holes P j := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [prefixHoles,ih]
    unfold holes
    rw [List.filter_cons]
    have h : 1 &&& (x >>> j) ≤ 1 := Nat.and_le_left
    by_cases e : 1 &&& (x >>> j) = 0
    · simp [Nat.testBit,e]
    · have h1 : 1 &&& (x >>> j) = 1 := by omega
      simp [Nat.testBit,h1,Nat.add_comm]

/-- A set bit at j witnesses some previously chosen row separating
columns j and j+1. -/
def separated : List Nat → Nat
  | [] => 0
  | x::xs => (x ^^^ (x >>> 1)) ||| separated xs

theorem same_at {P : List Nat} {j : Nat} (e : (separated P).testBit j = false) :
    ∀ x ∈ P, x.testBit j = x.testBit (j+1) := by
  induction P with
  | nil => simp
  | cons x P ih =>
    rw [separated,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.add_comm 1 j,Bool.or_eq_false_iff] at e
    intro y h
    rcases List.mem_cons.mp h with rfl|h
    · have f := e.1
      cases e1 : y.testBit j <;> cases e2 : y.testBit (j+1) <;> simp_all
    · exact ih e.2 y h

def omitPlane (j : Nat) := planeFast j ^^^ ((1 <<< 2048) - 1)

theorem omitPlane_bit (j x : Nat) (hj : j < 11) (bx : x < 2048) :
    (omitPlane j).testBit x = !(x.testBit j) := by
  rw [omitPlane,Nat.testBit_xor,planeFast_bit _ _ hj bx,cut_range _ _ bx]
  cases x.testBit j <;> rfl

def degreeCut (j h r V : Nat) : Nat :=
  if h > 6 then 0 else
  if h+r < 2 then 0 else
  if h = 6 then V &&& omitPlane j else
  if h+r = 2 then V &&& planeFast j else V

theorem degreeCut_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (b : V.testBit x = true)
    (j : Nat) (hj : j < 11) :
    (degreeCut j (prefixHoles j P) (14-P.length) V).testBit x = true := by
  have col := v.cols j hj
  have bx := v.bd _ (List.mem_append_right _ List.mem_cons_self)
  have len := v.len
  rw [List.length_append,List.length_cons] at len
  have ht : holes T j ≤ T.length := List.length_filter_le _ _
  have eq : holes (P ++ x::T) j = holes P j + (if x.testBit j then 1 else 0) + holes T j := by
    rw [holes,List.filter_append,List.length_append,List.filter_cons]
    cases h : x.testBit j <;> simp [holes] <;> omega
  have i : (if x.testBit j then 1 else 0) ≤ 1 := by split <;> decide
  have h6 : ¬ holes P j > 6 := by omega
  have h4 : ¬ holes P j + (14 - P.length) < 2 := by omega
  rw [prefixHoles_eq,degreeCut,ite_eq_right h6,ite_eq_right h4]
  split
  · have e : x.testBit j = false := by cases e : x.testBit j <;> simp_all <;> omega
    rw [Nat.testBit_and,b,omitPlane_bit _ _ hj bx,e]; rfl
  · split
    · have e : x.testBit j = true := by cases e : x.testBit j <;> simp_all <;> omega
      rw [Nat.testBit_and,b,planeFast_bit _ _ hj bx,e]; rfl
    · exact b

def tieCut (j d V : Nat) : Nat :=
  if j < 10 then
    if d.testBit j then V else V &&& (omitPlane j ||| planeFast (j+1))
  else V

theorem tieCut_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T)) (b : V.testBit x = true)
    (j : Nat) : (tieCut j (separated P) V).testBit x = true := by
  have bx := v.bd _ (List.mem_append_right _ List.mem_cons_self)
  rw [tieCut]
  split
  · rename_i h
    cases e : (separated P).testBit j with
    | true => exact b
    | false =>
      have jj : j+1 < 11 := by omega
      rw [ite_eq_right (by decide : ¬ false = true),Nat.testBit_and,b,Bool.true_and,Nat.testBit_or,
        omitPlane_bit _ _ (by omega) bx,planeFast_bit _ _ jj bx]
      cases s : x.testBit j with
      | true => rw [tied o v j jj (same_at e) s]; rfl
      | false => rfl
  · exact b

def screenCols (P : List Nat) (r d : Nat) : Nat → Nat → Nat
  | 0, V => V
  | j+1, V =>
    if V = 0 then 0 else
    screenCols P r d j (tieCut j d (degreeCut j (prefixHoles j P) r V))

theorem screenCols_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T)) (b : V.testBit x = true)
    (n : Nat) (hn : n ≤ 11) :
    (screenCols P (14-P.length) (separated P) n V).testBit x = true := by
  induction n generalizing V with
  | zero => exact b
  | succ j ih =>
    have ne : V ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at b; contradiction
    rw [screenCols,ite_eq_right ne]
    exact ih (tieCut_ok v o (degreeCut_ok v b j hn) j) (by omega)

def weightCut (k V : Nat) : Nat :=
  if 6 ≤ k then V else V &&& (unFast (k+1) 0 ^^^ ((1 <<< 2048) - 1))

theorem weightCut_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (s : Sorted (P ++ x::T)) (b : V.testBit x = true) :
    (weightCut ((60-cost P)/(14-P.length)) V).testBit x = true := by
  have bx := v.bd _ (List.mem_append_right _ List.mem_cons_self)
  have len := v.len
  rw [List.length_append,List.length_cons] at len
  have le : pc x ≤ (60-cost P)/(14-P.length) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 14-P.length)).mpr
    rw [Nat.mul_comm]
    have h := budget_ok v s
    omega
  rw [weightCut]
  split
  · exact b
  · have no : (unFast ((60-cost P)/(14-P.length)+1) 0).testBit x = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      rw [unFast_bit _ 0 _ (by decide) bx,Nat.or_zero] at e
      omega
    rw [Nat.testBit_and,b,Nat.testBit_xor,no,cut_range _ _ bx]; rfl

def screen (P : List Nat) (V : Nat) : Nat :=
  if V = 0 then 0 else
  let r := 14-P.length
  screenCols P r (separated P) 11 (weightCut ((60-cost P)/r) V)

theorem screen_ok {P T : List Nat} {x V : Nat}
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T))
    (s : Sorted (P ++ x::T)) (b : V.testBit x = true) :
    (screen P V).testBit x = true := by
  have ne : V ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at b; contradiction
  rw [screen,ite_eq_right ne]
  exact screenCols_ok v o (weightCut_ok v s b) 11 (Nat.le_refl _)

end Nine.Wide
#print axioms Nine.Wide.screen_ok
