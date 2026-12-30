module
public import NineIFast
public import HValid
@[expose] public section

/-!
Encoding a minimum union bound by forcing selected coordinates.
Starting with the mask of all possible weights ≥ t, force one
coordinate j by retaining the high halves of each pair of adjacent
blocks of length 2^j and copying them into the low halves.
-/
namespace High

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

/-- The quotient is a sequence of equal-sized low halves, shifted left
to select the high halves. All fourteen cases are checked. -/
def plane (j : Nat) : Nat :=
  let width := Nat.shiftLeft 1 j
  let divisor := Nat.add (Nat.shiftLeft 1 width) 1
  Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 16384) 1) divisor) width

theorem planes_eq : ∀ j : Fin 14,
    plane j.val = Nine.superAux 14 (2^j.val) := by decide +kernel

theorem plane_eq (j : Nat) (bj : j < 14) : plane j = Nine.superAux 14 (2^j) :=
  planes_eq ⟨j,bj⟩

theorem plane_bit (j m : Nat) (bj : j < 14) (bm : m < 16384) :
    (plane j).testBit m = m.testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [plane_eq j bj,Nine.superAux_bit,and_iff_right (show m < 2^14 from bm)]
  constructor
  · intro h
    exact h j bj (by simp)
  · intro h i _ e
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at e
    subst i
    exact h

def seedAux : Nat → Nat → Nat
  | 0,t => cond (Nat.beq t 0) 1 0
  | n+1,t =>
    let width := Nat.shiftLeft 1 n
    let lo := Nat.land (seedAux n t) (Nat.sub (Nat.shiftLeft 1 width) 1)
    Nat.lor lo (Nat.shiftLeft (seedAux n (Nat.sub t 1)) width)

theorem seedAux_eq (n t : Nat) : seedAux n t = Nine.IB.paint n 0 t := by
  induction n generalizing t with
  | zero => cases t <;> rfl
  | succ n ih =>
    rw [seedAux,Nine.IB.paint]
    have e : Nine.IB.fill n 0 = 0 := by simp [Nine.IB.fill]
    simp only [Nat.zero_mod,e,Nat.sub_zero,← ih]
    change ((_ &&& (1 <<< (1 <<< n)) - 1) ||| (_ <<< (1 <<< n))) = _
    rw [Nat.shiftLeft_eq 1 n,Nat.one_mul,Nat.shiftLeft_eq 1 (2^n),Nat.one_mul]
    rfl

def seed (t : Nat) : Nat := seedAux 14 t

theorem seed_bit (t m : Nat) (bm : m < 16384) :
    (seed t).testBit m = true ↔ t ≤ pc m := by
  rw [seed,seedAux_eq,Nine.IB.paint_correct _ _ _ _ bm,Nat.zero_or]
  rfl

theorem set_j (m j : Nat) (lo : m.testBit j = false) :
    m ||| 2^j = m + 2^j := by
  have cap := Nat.mod_lt m (Nat.two_pow_pos (j+1))
  have cap' : m % 2^(j+1) < 2^j := by
    apply Decidable.byContradiction; intro bad
    have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt bad) cap
    simp [lo] at e
  have cap2 : m % 2^(j+1) + 2^j < 2^(j+1) := by rw [Nat.pow_succ] at cap' ⊢; omega
  have split : m = 2^(j+1) * (m / 2^(j+1)) + m % 2^(j+1) := (Nat.div_add_mod m _).symm
  conv => lhs; lhs; rw [split]
  conv => rhs; lhs; rw [split]
  rw [Nat.add_assoc,Nat.two_pow_add_eq_or_of_lt cap,Nat.or_assoc,Nat.or_two_pow_eq_add_of_lt cap',
      Nat.two_pow_add_eq_or_of_lt cap2]

def pull (j s : Nat) : Nat :=
  let kept := s &&& plane j
  kept ||| (kept >>> (2^j))

theorem pull_bit (j s m : Nat) (bj : j < 14) (bm : m < 16384) :
    (pull j s).testBit m = s.testBit (m ||| 2^j) := by
  have hor : m ||| 2^j < 16384 :=
    Nat.or_lt_two_pow (n:=14) bm (Nat.pow_lt_pow_right (by decide) bj)
  simp only [pull,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_and,plane_bit _ _ bj bm]
  rw [Nat.add_comm (2^j) m]
  cases h : m.testBit j with
  | false =>
    rw [← set_j _ _ h,plane_bit _ _ bj hor]
    simp
  | true =>
    have e : m ||| 2^j = m := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : j = i
      · subst i; simp [h]
      · simp [hi]
    rw [e]
    by_cases cap : m + 2^j < 16384
    · rw [plane_bit _ _ bj cap,Nat.add_comm m,Nat.testBit_two_pow_add_eq,h]
      simp
    · have no : (plane j).testBit (m + 2^j) = false := by
        apply Bool.eq_false_iff.mpr
        intro a
        rw [plane_eq j bj] at a
        exact cap ((Nine.superAux_bit _ _ _).mp a).1
      simp [no]

theorem mask_step (v n : Nat) :
    v % 2^(n+1) = if v.testBit n then 2^n ||| (v % 2^n) else v % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  split
  · rename_i h
    rcases Nat.lt_trichotomy i n with lt|rfl|gt
    · simp [lt,Nat.ne_of_gt lt,show i < n+1 by omega]
    · simp [h]
    · simp [Nat.ne_of_lt gt,show ¬ i < n+1 by omega,show ¬ i < n by omega]
  · rename_i h
    by_cases hi : i = n
    · subst i; simp [h]
    · have he : (i < n+1) = (i < n) := propext (by omega)
      simp [he]

def force : Nat → Nat → Nat → Nat
  | 0,_,s => s
  | n+1,v,s =>
    let a := force n v s
    if v.testBit n then pull n a else a

theorem force_bit (n v s m : Nat) (bn : n ≤ 14) (bm : m < 16384) :
    (force n v s).testBit m = s.testBit (m ||| (v % 2^n)) := by
  induction n generalizing m with
  | zero => simp [force,Nat.mod_one]
  | succ n ih =>
    rw [force,mask_step]
    have hn : n < 14 := bn
    have hor : m ||| 2^n < 16384 :=
      Nat.or_lt_two_pow (n:=14) bm (Nat.pow_lt_pow_right (by decide) hn)
    cases h : v.testBit n with
    | false => simpa only [h,Bool.false_eq_true,ite_false] using ih m (by omega) bm
    | true =>
      simp only [ite_true,pull_bit n _ m hn bm,ih _ (by omega) hor,Nat.or_assoc]


def atCoord (q h v s : Nat) : Nat :=
  let kept := Nat.land s h
  cond (Nat.beq (Nat.land v q) 0) s (Nat.lor kept (Nat.shiftRight kept q))

theorem atCoord_eq (j v s : Nat) :
    atCoord (2^j) (plane j) v s = if v.testBit j then pull j s else s := by
  have e : (v &&& 2^j) = (if v.testBit j then 2^j else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = j
    · subst i; cases h : v.testBit j <;> simp [h]
    · split <;> simp [Ne.symm hi]
  unfold atCoord
  change cond (Nat.beq (v &&& 2^j) 0) s (pull j s) = _
  rw [e]
  cases h : v.testBit j with
  | false => rfl
  | true =>
    have nz : Nat.beq (2^j) 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      exact Nat.ne_of_gt (Nat.two_pow_pos j) (Nat.eq_of_beq_eq_true hit)
    simp [nz]

def combined (v s : Nat) : Nat :=
  let w0 := s
  let w1 := atCoord (2^0) (plane 0) v w0
  let w2 := atCoord (2^1) (plane 1) v w1
  let w3 := atCoord (2^2) (plane 2) v w2
  let w4 := atCoord (2^3) (plane 3) v w3
  let w5 := atCoord (2^4) (plane 4) v w4
  let w6 := atCoord (2^5) (plane 5) v w5
  let w7 := atCoord (2^6) (plane 6) v w6
  let w8 := atCoord (2^7) (plane 7) v w7
  let w9 := atCoord (2^8) (plane 8) v w8
  let w10 := atCoord (2^9) (plane 9) v w9
  let w11 := atCoord (2^10) (plane 10) v w10
  let w12 := atCoord (2^11) (plane 11) v w11
  let w13 := atCoord (2^12) (plane 12) v w12
  let w14 := atCoord (2^13) (plane 13) v w13
  w14

theorem combined_eq (v s : Nat) : combined v s = force 14 v s := by
  simp only [combined,atCoord_eq]
  rfl

def un (t v : Nat) := combined v (seed t)

theorem un_bit (t v m : Nat) (bv : v < 16384) (bm : m < 16384) :
    (un t v).testBit m = true ↔ t ≤ pc (m ||| v) := by
  rw [un,combined_eq,force_bit _ _ _ _ (by decide) bm,Nat.mod_eq_of_lt (show v < 2^14 from bv)]
  exact seed_bit _ _ (Nat.or_lt_two_pow (n:=14) bm bv)

end High
#print axioms High.un_bit
#print axioms High.plane_bit
