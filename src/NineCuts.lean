module
public import NineTie
@[expose] public section


/-!
Fast certificate checks. Equal row counts plus complete multiset erasure
prove permutation, including repeated row masks. The column check is identical.
Digits are emitted directly and the 14 population bits are summed explicitly.
-/
namespace Nine

def emit9 (m : Nat) : List Nat → Nat
  | [] => 0
  | j::T => (1 &&& (m >>> j)) + 2 * emit9 m T

def drop9 : List Nat → List Nat → Bool
  | [], T => T.isEmpty
  | x::X, T => drop9 X (T.erase x)

def perm9 (V W : List Nat) : Bool :=
   (V.length == W.length) && drop9 V W

def pc9 (x : Nat) : Nat :=
   (1 &&& (x >>> 0)) + (1 &&& (x >>> 1)) + (1 &&& (x >>> 2)) + (1 &&& (x >>> 3)) + (1 &&& (x >>> 4)) + (1 &&& (x >>> 5)) + (1 &&& (x >>> 6)) + (1 &&& (x >>> 7)) + (1 &&& (x >>> 8)) + (1 &&& (x >>> 9)) + (1 &&& (x >>> 10)) + (1 &&& (x >>> 11)) + (1 &&& (x >>> 12)) + (1 &&& (x >>> 13))

def cmp9 (Q : List Nat) : List Nat → List Nat → Bool
  | x::X, y::Y =>
    let z := emit9 y Q
    bif z == x then cmp9 Q X Y else decide (x < z) && decide (pc9 y ≤ pc9 x)
  | _,_ => false

def speed9 (W V Q : List Nat) : Bool := perm9 V W && perm9 Q (List.range 11) && cmp9 Q W V

theorem one_digit9 (x j : Nat) :
    1 &&& (x >>> j) = (if x.testBit j then 1 else 0) := by
  simp only [Nat.testBit, Nat.one_and_eq_mod_two,bne_iff_ne]
  have h := Nat.mod_lt (x >>> j) (by decide : 0 < 2)
  split <;> omega

theorem emit9_eq (m : Nat) (Q : List Nat) : emit9 m Q = remask Q m := by
  unfold remask
  induction Q with
  | nil => rfl
  | cons j T ih => rw [emit9,List.map_cons,MasksTail.addDigits,ih,one_digit9]

theorem pc9_eq (m : Nat) : pc9 m = pc m := by
  have step (n : Nat) :
      ((List.range (n+1)).filter m.testBit).length =
      ((List.range n).filter m.testBit).length + (1 &&& (m >>> n)) := by
    rw [List.range_succ,List.filter_append,List.length_append,one_digit9]
    cases h : m.testBit n <;> simp [h]
  change pc9 m = ((List.range 14).filter m.testBit).length
  rw [show 14 = 13+1 by rfl,step]
  repeat rw [step]
  rw [show ((List.range 0).filter m.testBit).length = 0 by rfl,Nat.zero_add]
  rfl

theorem drop9_perm {V W : List Nat} (len : V.length ≤ W.length)
    (h : drop9 V W = true) : V.Perm W := by
  induction V generalizing W with
  | nil =>
    simp only [drop9,List.isEmpty_iff] at h
    subst W
    exact List.Perm.refl _
  | cons x X ih =>
    rw [List.length_cons] at len
    rw [drop9] at h
    have rem : X.length ≤ (W.erase x).length := by
      rw [List.length_erase]
      split <;> omega
    have t := ih rem h
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨?_,t⟩
    by_cases hx : x ∈ W
    · exact hx
    · have e := t.length_eq
      rw [List.erase_of_not_mem hx] at e
      omega

theorem perm9_perm {V W : List Nat} (h : perm9 V W = true) : V.Perm W := by
  simp only [perm9,Bool.and_eq_true,beq_iff_eq] at h
  exact drop9_perm (Nat.le_of_eq h.1) h.2

theorem cmp9_eq (Q W V : List Nat) : cmp9 Q W V = improve9 Q W V := by
  induction W generalizing V with
  | nil => cases V <;> rfl
  | cons x X ih =>
    cases V with
    | nil => rfl
    | cons y Y =>
      simp only [cmp9,improve9,emit9_eq,pc9_eq,ih]
      by_cases eq : remask Q y = x
      · simp [eq]
      · simp [eq]

theorem speed9_sound {W V Q : List Nat} (h : speed9 W V Q = true) : shrink9 W V Q = true := by
  simp only [speed9,Bool.and_eq_true,cmp9_eq] at h
  simp only [shrink9,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨perm9_perm h.1.1,perm9_perm h.1.2⟩,h.2⟩

def cut9 (P : List Nat) (x : Nat) (V Q : List Nat) : Bool :=
  speed9 (P ++ [x]) V Q

theorem cut9_no {P T : List Nat} {x : Nat} {V Q : List Nat}
    (opt : Optimal (P ++ x::T)) (v : Valid (P ++ x::T))
    (e : cut9 P x V Q = true) : False := by
  have pref : Optimal (P ++ [x]) := by
    apply Optimal.prefix (T := T)
    simpa using opt
  have bound (m) (hm : m ∈ P ++ [x]) : m < 2048 := by
    apply v.bd
    simp only [List.mem_append,List.mem_singleton] at hm
    rcases hm with h|rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ List.mem_cons_self
  exact shrink9_no pref bound (speed9_sound e)

end Nine
#print axioms Nine.cut9_no
