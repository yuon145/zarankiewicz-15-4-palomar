module
public import MaskEncoding
@[expose] public section


/-! Integer keys for the two ordered candidate lists in degree8.cpp.
Swapping adjacent columns with equal earlier bits preserves all previous
row masks. On the first row where the lower bit is zero and the higher
bit is one, the swap strictly decreases the key. -/
namespace Phase72
open Z15 Z15Review71

def rowKey (m : Nat) := 256 * pc 8 m + m

def colKey (m : Nat) := 16384 * (14 - pc 14 m) + m

theorem pc_le (n m : Nat) : pc n m ≤ n := by
  induction n generalizing m with
  | zero => simp [pc]
  | succ n ih =>
    rw [pc]
    have := ih (m / 2)
    omega

theorem rowKey_le {m n : Nat} (hm : m < 256) (hn : n < 256) :
    rowKey m ≤ rowKey n ↔ pc 8 m < pc 8 n ∨ pc 8 m = pc 8 n ∧ m ≤ n := by
  unfold rowKey
  omega

theorem colKey_le {m n : Nat} (hm : m < 16384) (hn : n < 16384) :
    colKey m ≤ colKey n ↔ pc 14 n < pc 14 m ∨ pc 14 m = pc 14 n ∧ m ≤ n := by
  have low := pc_le 14 m
  have high := pc_le 14 n
  unfold colKey
  omega

theorem pack_eq_swap (p : I → Bool) (L R : List I) (a b : I) (h : p a = p b) :
    pack p (L ++ b :: a :: R) = pack p (L ++ a :: b :: R) := by
  induction L with
  | nil => simp only [List.nil_append, pack, h]
  | cons j L ih => simp only [List.cons_append, pack, ih]

theorem pack_lt_swap (p : I → Bool) (L R : List I) (a b : I)
    (ha : p a = false) (hb : p b = true) :
    pack p (L ++ b :: a :: R) < pack p (L ++ a :: b :: R) := by
  induction L with
  | nil => simp [pack, ha, hb]; omega
  | cons j L ih =>
    rw [List.cons_append, List.cons_append, pack, pack]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ih (by decide)) _

theorem pack_pc_perm (p : I → Bool) {L S : List I} {n : Nat}
    (len : L.length = n) (h : S.Perm L) :
    pc n (pack p S) = pc n (pack p L) := by
  have es := pack_pc p S
  rw [h.length_eq, len] at es
  have el := pack_pc p L
  rw [len] at el
  exact es.trans ((h.filter p).length_eq.trans el.symm)

theorem key_lt_swap (p : I → Bool) (L R : List I) (a b : I)
    (len : (L ++ a :: b :: R).length = 8) (ha : p a = false) (hb : p b = true) :
    rowKey (pack p (L ++ b :: a :: R)) < rowKey (pack p (L ++ a :: b :: R)) := by
  have perm := (List.Perm.swap a b R).append_left L
  unfold rowKey
  rw [pack_pc_perm p len perm]
  exact Nat.add_lt_add_left (pack_lt_swap p L R a b ha hb) _

theorem pack_bits (p : I → Bool) (L R : List I) (a b : I) :
    (pack p (L ++ a :: b :: R)).testBit L.length = p a ∧
    (pack p (L ++ a :: b :: R)).testBit (L.length + 1) = p b := by
  rw [read_bit,read_bit,List.getElem?_append_right (Nat.le_refl L.length),
      List.getElem?_append_right (Nat.le_succ L.length)]
  simp

end Phase72
