module
public import TailBits8
@[expose] public section


/-! A candidate is a single ten-bit row. Its index in a 1024-bit
characteristic vector is the row value itself. -/
namespace EightB.Tail
set_option exponentiation.threshold 1024

def fullness (S : List Nat) (n : Nat) : Nat :=
  if cost S + n*5 > 53 ∨ cost S + n*6 < 50 then 0
  else if cost S + n*5 = 53 then w5 else w56

theorem cost_app (A B : List Nat) : cost (A++B) = cost A + cost B := by
  simp [cost, List.sum_append]

theorem cost_bound (L : List Nat) (w : ∀ x ∈ L, 5 ≤ pc x ∧ pc x ≤ 6) :
    L.length*5 ≤ cost L ∧ cost L ≤ L.length*6 := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    have hh := w x (by simp)
    have h := ih (fun y hy => w y (by simp [hy]))
    rw [show cost (x::L) = pc x + cost L by simp [cost],List.length_cons]
    omega

theorem fullness_ok {S Z : List Nat} {x k n : Nat}
    (v : Valid (S++x::Z) k) (t : ∀ m ∈ x::Z, 5 ≤ pc m) (e : n = Z.length + 1) :
    (fullness S n).testBit x = true := by
  have w : ∀ m ∈ x::Z, 5 ≤ pc m ∧ pc m ≤ 6 := by
    intro m hm
    exact ⟨t m hm,(v.wt m (List.mem_append_right _ hm)).2⟩
  have xw := w x (by simp)
  have h := cost_bound Z (fun y hy => w y (by simp [hy]))
  have b := weights x (v.bd _ (by simp))
  have su := v.sum
  rw [cost_app,show cost (x::Z) = pc x + cost Z by simp [cost]] at su
  have c := v.cap
  unfold fullness
  split
  · omega
  split
  · exact b.1 (by omega)
  · exact b.2 xw.1 xw.2

def allRows : Nat := 2^1024 - 1

def gate (s n j : Nat) : Nat :=
  if s > 6 ∨ s+n < 5 then 0
  else if s = 6 then (allRows ^^^ has j)
  else if s+n = 5 then has j
  else allRows

theorem gate_ok {s n j x r : Nat} (hx : x < 1024) (hj : j < 10)
    (hr : r < n) (h : 5 ≤ s + ((if x.testBit j then 1 else 0) + r) ∧
    s + ((if x.testBit j then 1 else 0) + r) ≤ 6) :
    (gate s n j).testBit x = true := by
  have all : allRows.testBit x = true := by rw [allRows,Nat.testBit_two_pow_sub_one, decide_eq_true hx]
  unfold gate
  cases p : x.testBit j <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at h
  · split
    · omega
    split
    · rw [Nat.testBit_xor, all, hasBit x j hx hj,p]; decide
    split
    · omega
    · exact all
  · split
    · omega
    split
    · omega
    split
    · rw [hasBit x j hx hj,p]
    · exact all

def guardCols (S : List Nat) (n : Nat) : List Nat → Nat → Nat
  | [], b => b
  | j::J, b => gate (holes S j) n j &&& guardCols S n J b

theorem holes_app (A B : List Nat) (j : Nat) :
    holes (A++B) j = holes A j + holes B j := by simp [holes,List.filter_append]

theorem holes_cons (m : Nat) (Z : List Nat) (j : Nat) :
    holes (m::Z) j = (if m.testBit j then 1 else 0) + holes Z j := by
  cases h : m.testBit j <;> simp [holes, h, Nat.add_comm]

theorem guard_ok {S Z : List Nat} {x k n b : Nat}
    (v : Valid (S++x::Z) k) (e : n = Z.length + 1) (hb : b.testBit x = true)
    (J : List Nat) (hj : ∀ j ∈ J, j < 10) :
    (guardCols S n J b).testBit x = true := by
  induction J with
  | nil => exact hb
  | cons j J ih =>
    have hj0 := hj j (by simp)
    have hc := v.cols j hj0
    rw [holes_app,holes_cons] at hc
    have r : holes Z j ≤ Z.length := List.length_filter_le _ _
    rw [guardCols, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨gate_ok (v.bd _ (by simp)) hj0 (by omega : holes Z j < n) hc,
      ih (fun l hl => hj l (by simp [hl]))⟩

end EightB.Tail
