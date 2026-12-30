module
public import Extend
@[expose] public section


/-! Bit-parallel candidate tables. Bit m represents the raw 14-bit column
mask m. Each lookup is total. For out-of-table inputs use the mathematical
definition without array access. The proofs use no table evaluation. -/
namespace Phase72
open Z15Review71

def markBit (p : Nat → Bool) (b m : Nat) := if p m then b ||| (1 <<< m) else b

def bitset (p : Nat → Bool) := colPool.foldl (markBit p) 0

theorem markBit_fold (p : Nat → Bool) (L : List Nat) (b m : Nat) :
    (L.foldl (markBit p) b).testBit m = true ↔
    b.testBit m = true ∨ (m ∈ L ∧ p m = true) := by
  induction L generalizing b with
  | nil => simp
  | cons j J ih =>
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases e : m = j
    · subst j
      cases h : p m <;> simp [markBit,h,Nat.one_shiftLeft,Nat.testBit_or]
    · cases h : p j <;> simp [markBit,h,Nat.one_shiftLeft,Nat.testBit_or,e,Ne.symm e]

theorem bitset_spec (p : Nat → Bool) (m : Nat) :
    (bitset p).testBit m = true ↔ m ∈ colPool ∧ p m = true := by
  rw [bitset,markBit_fold,Nat.zero_testBit]
  simp

@[noinline] def allBits := bitset (fun _ => true)

theorem all_spec (m : Nat) : allBits.testBit m = true ↔ m ∈ colPool := by
  rw [allBits,bitset_spec]
  simp

namespace Tab

@[inline] def read (a : Array Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if h : i < a.size then a[i] else f i

theorem read_ofFn (n : Nat) (f : Nat → Nat) (i : Nat) :
    read (Array.ofFn (fun x : Fin n => f x.val)) f i = f i := by
  unfold read
  split
  · rw [Array.getElem_ofFn]
  · rfl

def heavy (d : Nat) := bitset (fun m => decide (d ≤ pc 14 m))
@[noinline] def highTable := Array.ofFn (fun d : Fin 15 => heavy d.val)

def below (d : Nat) := bitset (fun m => decide (pc 14 m < d))
@[noinline] def lowTable := Array.ofFn (fun d : Fin 16 => below d.val)
def smallBits (d : Nat) := read lowTable below d

theorem below_spec (d m : Nat) :
    (smallBits d).testBit m = true ↔ m ∈ colPool ∧ pc 14 m < d := by
  rw [smallBits,lowTable,read_ofFn,below,bitset_spec,decide_eq_true_eq]

def orderRaw (s : Nat) :=
  if s < 16384 then
    let w := pc 14 s
    smallBits w ||| ((smallBits (w+1) >>> s) <<< s)
  else bitset (fun m => decide (colKey s ≤ colKey m))

theorem orderRaw_spec (s m : Nat) :
    (orderRaw s).testBit m = true ↔ m ∈ colPool ∧ colKey s ≤ colKey m := by
  unfold orderRaw
  split
  next hs =>
    simp only [Nat.testBit_or,Bool.or_eq_true,below_spec,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
    by_cases e : s ≤ m
    · rw [Nat.add_sub_of_le e]
      by_cases hm : m ∈ colPool
      · rw [colKey_le hs ((mem_colPool m).mp hm).1]
        simp only [hm,true_and]
        omega
      · simp [hm]
    · by_cases hm : m ∈ colPool
      · rw [colKey_le hs ((mem_colPool m).mp hm).1]
        simp only [hm,true_and]
        omega
      · simp [hm,show ¬ m ≥ s from e]
  · rw [bitset_spec,decide_eq_true_eq]

@[noinline] def orderTable := Array.ofFn (fun s : Fin 16384 => orderRaw s.val)

def clear (k : Nat) := bitset (fun m => !m.testBit k)
@[noinline] def clearTable := Array.ofFn (fun k : Fin 14 => clear k.val)
def clearBits (k : Nat) := read clearTable clear k

theorem clear_spec (k m : Nat) :
    (clearBits k).testBit m = true ↔ m ∈ colPool ∧ m.testBit k = false := by
  rw [clearBits,clearTable,read_ofFn,clear,bitset_spec]
  simp

theorem pc_inc (k x : Nat) :
    pc (k+1) x = pc k x + (if x.testBit k then 1 else 0) := by
  induction k generalizing x with
  | zero =>
    simp only [pc,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega
  | succ k ih =>
    rw [show pc (k+1+1) x = x%2 + pc (k+1) (x/2) from rfl,
        show pc (k+1) x = x%2 + pc k (x/2) from rfl, Nat.testBit_succ,ih]
    omega

end Tab

open Tab

def heavyBits (d : Nat) := read highTable heavy d
def orderBits (s : Nat) := read orderTable orderRaw s

theorem heavy_spec (d m : Nat) :
    (heavyBits d).testBit m = true ↔ m ∈ colPool ∧ d ≤ pc 14 m := by
  rw [heavyBits,highTable,read_ofFn,heavy,bitset_spec,decide_eq_true_eq]

theorem order_spec (s m : Nat) :
    (orderBits s).testBit m = true ↔ m ∈ colPool ∧ colKey s ≤ colKey m := by
  rw [orderBits,orderTable,read_ofFn,orderRaw_spec]

namespace Tab

/-- The four words encode intersection counts ≤ 0, ≤ 1, ≤ 2 and ≤ 3. -/
structure Window where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

def countWords (s : Nat) : Nat → Window
  | 0 => ⟨allBits,allBits,allBits,allBits⟩
  | k+1 =>
    let w := countWords s k
    if s.testBit k then
      let z := clearBits k
      ⟨w.b0 &&& z, (w.b1 &&& z) ||| w.b0, (w.b2 &&& z) ||| w.b1, (w.b3 &&& z) ||| w.b2⟩
    else w

theorem countWords_spec (s k m : Nat) :
    ((countWords s k).b0.testBit m = true ↔ m ∈ colPool ∧ pc k (s &&& m) ≤ 0) ∧
    ((countWords s k).b1.testBit m = true ↔ m ∈ colPool ∧ pc k (s &&& m) ≤ 1) ∧
    ((countWords s k).b2.testBit m = true ↔ m ∈ colPool ∧ pc k (s &&& m) ≤ 2) ∧
    ((countWords s k).b3.testBit m = true ↔ m ∈ colPool ∧ pc k (s &&& m) ≤ 3) := by
  induction k with
  | zero => simp [countWords,pc,all_spec]
  | succ k ih =>
    obtain ⟨w0,w1,w2,w3⟩ := ih
    rw [countWords,pc_inc k (s &&& m),Nat.testBit_and]
    cases hs : s.testBit k
    · simp [w0,w1,w2,w3]
    · simp only [ite_true,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,
        Bool.and_eq_true,clear_spec,w0,w1,w2,w3]
      by_cases hm : m ∈ colPool
      · cases hbit : m.testBit k <;> simp [hm] <;> omega
      · simp [hm]

def okRaw (s : Nat) := (countWords s 14).b3
@[noinline] def okTable := Array.ofFn (fun s : Fin 16384 => okRaw s.val)

end Tab

def okBits (s : Nat) := read okTable okRaw s

theorem ok_spec (s m : Nat) :
    (okBits s).testBit m = true ↔ m ∈ colPool ∧ pc 14 (s &&& m) ≤ 3 := by
  rw [okBits,okTable,read_ofFn,okRaw]
  exact (countWords_spec s 14 m).2.2.2

end Phase72
