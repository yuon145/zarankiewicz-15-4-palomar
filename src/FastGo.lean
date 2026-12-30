module
public import Go
@[expose] public section


/-! Table-based evaluation of the popcounts for 8- and 14-bit masks.
Tables are computed by the original specification. Inputs are reduced
modulo the relevant power of two, with a proof for every natural input.
No compiled computation is used as a premise of any theorem. -/
namespace Phase72
open Z15Review71

theorem pc_mod (n m : Nat) : pc n (m % 2^n) = pc n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [pc,pc,Nat.pow_succ,Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,ih]

def counts8 : Array Nat := Array.ofFn fun i : Fin 256 => pc 8 i.val

def counts14 : Array Nat := Array.ofFn fun i : Fin 16384 => pc 14 i.val

@[inline] def pc8 (m : Nat) :=
  counts8[m % 256]'(by rw [counts8,Array.size_ofFn]; exact Nat.mod_lt _ (by decide))

@[inline] def pc14 (m : Nat) :=
  counts14[m % 16384]'(by rw [counts14,Array.size_ofFn]; exact Nat.mod_lt _ (by decide))

theorem pc8_eq (m : Nat) : pc8 m = pc 8 m := by
  simp only [pc8,counts8,Array.getElem_ofFn]
  exact pc_mod 8 m

theorem pc14_eq (m : Nat) : pc14 m = pc 14 m := by
  simp only [pc14,counts14,Array.getElem_ofFn]
  exact pc_mod 14 m

@[inline] def pcFast (n m : Nat) : Nat :=
  if n = 8 then pc8 m else if n = 14 then pc14 m else pc n m

@[csimp] theorem pc_eq_fast : pc = pcFast := by
  funext n m
  unfold pcFast
  split
  · subst n
    exact (pc8_eq m).symm
  · split
    · subst n
      exact (pc14_eq m).symm
    · rfl

/-- A direct specialization avoids relying on compiler rewrites of
already compiled callers in other modules. -/
def nextRowsFast (P pool : List Nat) (m fuel left : Nat) : List Nat :=
  let w := pc8 m
  let key := 256 * w + m
  let cap := left - fuel * w
  pool.filter fun u =>
    let wu := pc8 u
    decide (key ≤ 256 * wu + u) && decide (wu ≤ cap) &&
    P.all (fun a => decide (5 ≤ pc8 (a ||| u ||| m)))

theorem nextRowsFast_eq (P pool : List Nat) (m fuel left : Nat) :
    nextRowsFast P pool m fuel left = nextRows P pool m fuel left := by
  simp only [nextRowsFast,nextRows,rowKey,pc8_eq]
  rfl

def goFast (done : List Nat → Bool) : Nat → List Nat → List Nat → Nat → Bool
  | 0, P, _, _ => done P
  | fuel+1, P, pool, left =>
    let badMask := bad P
    let tiedMask := tie P
    pool.any fun m =>
      let w := pc8 m
      decide (w * (fuel + 1) ≤ left) &&
      decide (m &&& badMask = 0) &&
      decide (((m >>> 1) &&& not32 m &&& tiedMask) = 0) &&
      goFast done fuel (P ++ [m]) (nextRowsFast P pool m fuel left) (left - w)

theorem goFast_eq (done : List Nat → Bool) (n : Nat) (P pool : List Nat) (left : Nat) :
    goFast done n P pool left = go done n P pool left := by
  induction n generalizing P pool left with
  | zero => rfl
  | succ n ih =>
    rw [goFast,go]
    simp only [pc8_eq,nextRowsFast_eq,ih]

@[csimp] theorem go_eq_fast : go = goFast := by
  funext done n P pool left
  exact (goFast_eq done n P pool left).symm

end Phase72
