module
public import Extend
@[expose] public section


/-! Bit-parallel intersections over all ordered choices of positions.
    Short-circuiting at the empty set does not add any candidates.
    The existential scanner consumes a single set bit per iteration. -/
namespace Phase72

@[specialize] def foldBits (f : Nat → Nat) : List Nat → Nat → Nat
  | [], pool => pool
  | x :: L, pool => if pool = 0 then 0 else foldBits f L (pool &&& f x)

@[specialize] def foldPairs (f : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], pool => pool
  | x :: L, pool => if pool = 0 then 0 else foldPairs f L (foldBits (f x) L pool)

@[specialize] def foldTriples (f : Nat → Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], pool => pool
  | x :: L, pool => if pool = 0 then 0 else foldTriples f L (foldPairs (f x) L pool)

theorem foldBits_spec (f : Nat → Nat) (P : List Nat) (pool m : Nat) :
    (foldBits f P pool).testBit m = true ↔
    pool.testBit m = true ∧ P.all (fun a => (f a).testBit m) = true := by
  induction P generalizing pool with
  | nil => simp [foldBits]
  | cons a P ih =>
    rw [foldBits]
    split
    · subst pool; simp
    · rw [ih,Nat.testBit_and,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,and_assoc]

theorem foldPairs_spec (f : Nat → Nat → Nat) (P : List Nat) (pool m : Nat) :
    (foldPairs f P pool).testBit m = true ↔
    pool.testBit m = true ∧ ∀ a b, [a,b].Sublist P → (f a b).testBit m = true := by
  rw [← checkPairs_iff (fun a b => (f a b).testBit m)]
  induction P generalizing pool with
  | nil => simp [foldPairs,checkPairs]
  | cons a P ih =>
    rw [foldPairs]
    split
    · subst pool; simp
    · rw [ih,foldBits_spec,checkPairs,Bool.and_eq_true,and_assoc]

theorem foldTriples_spec (f : Nat → Nat → Nat → Nat) (P : List Nat) (pool m : Nat) :
    (foldTriples f P pool).testBit m = true ↔
    pool.testBit m = true ∧ ∀ a b c, [a,b,c].Sublist P → (f a b c).testBit m = true := by
  rw [← checkTriples_iff (fun a b c => (f a b c).testBit m)]
  induction P generalizing pool with
  | nil => simp [foldTriples,checkTriples]
  | cons a P ih =>
    rw [foldTriples]
    split
    · subst pool; simp
    · rw [ih,foldPairs_spec,checkTriples,Bool.and_eq_true,checkPairs_iff,and_assoc]

def dropTop (pool : Nat) := pool - (1 <<< pool.log2)

theorem dropTop_lt {pool : Nat} (h : pool ≠ 0) : dropTop pool < pool := by
  rw [dropTop,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.pow_pos (by decide))

theorem dropTop_bit {pool : Nat} (h : pool ≠ 0) (m : Nat) :
    (dropTop pool).testBit m = true ↔ m < pool.log2 ∧ pool.testBit m = true := by
  have hi : pool < 2 ^ (pool.log2 + 1) := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at hi
  have lo := Nat.log2_self_le h
  have e : pool % 2 ^ pool.log2 = dropTop pool := by
    rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega),dropTop,Nat.shiftLeft_eq,Nat.one_mul]
  rw [← e,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]

@[specialize] def anyBits (q : Nat → Bool) (pool : Nat) : Bool :=
  if _h : pool = 0 then false
  else q pool.log2 || anyBits q (dropTop pool)
termination_by pool
decreasing_by exact dropTop_lt _h

theorem anyBits_spec (q : Nat → Bool) (pool : Nat) :
    anyBits q pool = true ↔ ∃ m, pool.testBit m = true ∧ q m = true := by
  induction pool using Nat.strongRecOn with
  | ind pool ih =>
    rw [anyBits]
    by_cases h : pool = 0
    · subst pool; simp
    rw [dite_eq_right h,Bool.or_eq_true,ih _ (dropTop_lt h)]
    constructor
    · rintro (hit | ⟨m,hm,hit⟩)
      · exact ⟨_,Nat.testBit_log2 h,hit⟩
      · exact ⟨m,((dropTop_bit h m).mp hm).2,hit⟩
    · rintro ⟨m,hm,hit⟩
      rcases Nat.lt_trichotomy m pool.log2 with lt | eq | gt
      · exact Or.inr ⟨m,(dropTop_bit h m).mpr ⟨lt,hm⟩,hit⟩
      · exact Or.inl (eq ▸ hit)
      · have impossible := Nat.testBit_lt_two_pow ((Nat.log2_lt h).mp gt)
        rw [impossible] at hm
        contradiction

end Phase72
