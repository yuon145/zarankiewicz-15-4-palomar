module
public import Budget
public import Tie
public import Bad
@[expose] public section


/-!
Executable inner traversal. A prefix is the list of rows already chosen,
in increasing row-key order. Values may repeat. Unlike the C++ traversal,
the initial pool uses numeric order and every candidate is guarded
individually. Filtering by key includes the current value again.

The completeness proof works for any Boolean continuation 'done'.
It does not assert that a concrete run returns false.
-/
namespace Phase72
open Z15Review71

def Triple (U : List Nat) : Prop :=
  ∀ a b c : Nat, [a,b,c].Sublist U → 5 ≤ pc 8 (a ||| b ||| c)

def rowPool := (List.range 256).filter (fun m => decide (2 ≤ pc 8 m))

def nextRows (P pool : List Nat) (m fuel left : Nat) : List Nat :=
  pool.filter fun u =>
    decide (rowKey m ≤ rowKey u) &&
    decide (pc 8 u ≤ left - fuel * pc 8 m) &&
    P.all (fun a => decide (5 ≤ pc 8 (a ||| u ||| m)))

def go (done : List Nat → Bool) : Nat → List Nat → List Nat → Nat → Bool
  | 0, P, _, _ => done P
  | fuel+1, P, pool, left =>
    let badMask := bad P
    let tiedMask := tie P
    pool.any fun m =>
      decide (pc 8 m * (fuel + 1) ≤ left) &&
      decide (m &&& badMask = 0) &&
      decide (((m >>> 1) &&& not32 m &&& tiedMask) = 0) &&
      go done fuel (P ++ [m]) (nextRows P pool m fuel left) (left - pc 8 m)

theorem mem_rowPool (u : Nat) : u ∈ rowPool ↔ u < 256 ∧ 2 ≤ pc 8 u := by
  simp only [rowPool,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem nextRows_mem (P pool : List Nat) (m fuel left u : Nat) :
    u ∈ nextRows P pool m fuel left ↔
    u ∈ pool ∧ rowKey m ≤ rowKey u ∧ pc 8 u ≤ left - fuel * pc 8 m ∧
    ∀ a ∈ P, 5 ≤ pc 8 (a ||| u ||| m) := by
  simp only [nextRows,List.mem_filter,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,and_assoc]

/-- Positions, not distinct values: [a,m,u] may contain repeated masks. -/
theorem nextRows_trip {P T : List Nat} {m : Nat} (trip : Triple (P ++ m :: T))
    (a : Nat) (ha : a ∈ P) (u : Nat) (hu : u ∈ T) :
    5 ≤ pc 8 (a ||| u ||| m) := by
  have e := (List.singleton_sublist.mpr ha).append
    ((List.singleton_sublist.mpr hu).cons_cons m)
  rw [Nat.or_assoc a u m,Nat.or_comm u m,← Nat.or_assoc]
  exact trip a m u e

theorem go_complete_from (done : List Nat → Bool) (P T pool : List Nat) (left : Nat)
    (s : RowSorted T) (b : ∀ u ∈ T, u < 256) (havePool : ∀ u ∈ T, u ∈ pool)
    (ties : Tied (P ++ T)) (cols : ∀ k : Nat, k < 8 → countCol (P ++ T) k ≤ 5)
    (trip : Triple (P ++ T)) (cap : cost 8 T ≤ left) (ok : done (P ++ T) = true) :
    go done T.length P pool left = true := by
  induction T generalizing P pool left with
  | nil => simpa only [List.append_nil,List.length_nil,go] using ok
  | cons m T ih =>
    obtain ⟨now,later⟩ := go_budget m T left s b cap
    have good := bad_ok P T m cols
    have pair := ties P m T rfl
    have pool' : ∀ u ∈ T, u ∈ nextRows P pool m T.length left := by
      intro u hu
      exact (nextRows_mem _ _ _ _ _ _).mpr
        ⟨havePool u (List.mem_cons_of_mem m hu), (List.pairwise_cons.mp s).1 u hu,
          later u hu, fun a ha => nextRows_trip trip a ha u hu⟩
    have nextcap : cost 8 T ≤ left - pc 8 m := by
      rw [cost_cons] at cap
      exact Nat.le_sub_of_add_le' cap
    have e : (P ++ [m]) ++ T = P ++ m :: T := by
      rw [List.append_assoc,List.singleton_append]
    have next := ih (P ++ [m]) _ _ (rowSorted_tail s)
      (fun u hu => b u (List.mem_cons_of_mem m hu)) pool'
      (by rw [e]; exact ties) (by rw [e]; exact cols)
      (by rw [e]; exact trip) nextcap (by rw [e]; exact ok)
    rw [List.length_cons,go]
    apply List.any_eq_true.mpr
    refine ⟨m,havePool m List.mem_cons_self,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨now,good⟩,pair⟩,next⟩

theorem go_complete (done : List Nat → Bool) (U : List Nat) (s : RowSorted U)
    (b : ∀ u ∈ U, u < 256) (lo : ∀ u ∈ U, 2 ≤ pc 8 u)
    (ties : Tied U) (cols : ∀ k : Nat, k < 8 → countCol U k ≤ 5)
    (trip : Triple U) (cap : cost 8 U ≤ 40) (ok : done U = true) :
    go done U.length [] rowPool 40 = true :=
  go_complete_from done [] U rowPool 40 s b
    (fun u hu => (mem_rowPool u).mpr ⟨b u hu,lo u hu⟩) ties cols trip cap ok

/-- A failed current-row budget test persists at any later key in the
C++ row pool. These implications are separate from the Lean traversal. -/
theorem go_break {m u n left : Nat} (hm : m < 256) (hu : u < 256)
    (s : rowKey m ≤ rowKey u) (stop : left < pc 8 m * n) : left < pc 8 u * n :=
  Nat.lt_of_lt_of_le stop (Nat.mul_le_mul_right n (row_mono hm hu s))

theorem go_next_break {m u cap : Nat} (hm : m < 256) (hu : u < 256)
    (s : rowKey m ≤ rowKey u) (stop : cap < pc 8 m) : cap < pc 8 u :=
  Nat.lt_of_lt_of_le stop (row_mono hm hu s)

theorem extend_break {m u n need : Nat} (hm : m < 16384) (hu : u < 16384)
    (s : colKey m ≤ colKey u) (stop : pc 14 m * n < need) : pc 14 u * n < need :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (col_anti hm hu s)) stop

end Phase72
