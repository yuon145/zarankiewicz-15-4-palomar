module
public import Path73
public import NoDouble
@[expose] public section


/-! A path starting with [3,5,25] uses the entire deficit budget. The
first column is saturated, forcing two more rows that use bit zero.
The membership table below concerns a single mask, never a list of
possible completions. -/
namespace Phase73
open Phase72 Z15Review71 Phase72.DM

def bMasks : List Nat := [25,41,49,73,81,97,137,145,161,193]

theorem b_member : ∀ m : Fin 256, pc 8 m.val = 3 → m.val.testBit 0 = true →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) → m.val ∈ bMasks := by decide +kernel

theorem col_total (L : List Nat) : cost 8 L = sm (List.range 8) (countCol L) := by
  change sm L (pc 8) = _
  have e : sm L (pc 8) = sm L (fun m => sm (List.range 8) (bit m)) :=
    sm_congr (fun m _ => pc_eq_sum 8 m)
  rw [e, sm_swap L (List.range 8) bit]
  exact sm_congr fun k _ => (countCol_sum L k).symm

theorem first_col_full (L : List Nat) (total : 40 ≤ cost 8 L)
    (cap : ∀ k, k < 8 → countCol L k ≤ 5) : 5 ≤ countCol L 0 := by
  let J := [1,2,3,4,5,6,7]
  have bound := sm_mono (L := J) (f := countCol L) (g := fun _ => 5)
    (fun i hi => cap i ((by decide : ∀ k ∈ [1,2,3,4,5,6,7], k < 8) i hi))
  rw [sm_const,show J.length = 7 from rfl] at bound
  rw [col_total,show List.range 8 = 0 :: J from rfl,sm_cons] at total
  omega

theorem extract_pair (T : List Nat) (hc : 2 ≤ countCol T 0)
    (mem : ∀ m ∈ T, m.testBit 0 = true → m ∈ bMasks) :
    ∃ m n S, (m :: n :: S).Perm T ∧ m ∈ bMasks ∧ n ∈ bMasks := by
  let p := fun m : Nat => m.testBit 0
  have perm := List.filter_append_perm p T
  have all : ∀ m ∈ T.filter p, m ∈ bMasks :=
    fun _ hm => mem _ (List.mem_filter.mp hm).1 (List.mem_filter.mp hm).2
  change 2 ≤ (T.filter p).length at hc
  cases e : T.filter p with
  | nil => simp [e] at hc
  | cons m S =>
    cases S with
    | nil => simp [e] at hc
    | cons n R =>
      rw [e] at perm all
      exact ⟨m,n,R ++ T.filter (fun x => !p x),perm,all m (by simp),all n (by simp)⟩

theorem force_pair (z : List Nat) (d : Nat) (tail : List Nat)
    (hz : z = 3 :: 5 :: 25 :: d :: tail)
    (h : go (fun L => decide (L = z)) 14 [] rowPool 40 = true) :
    ∃ m n S, (m :: n :: S).Perm (d :: tail) ∧ m ∈ bMasks ∧ n ∈ bMasks := by
  obtain ⟨len,sorted,bd,cols,cap,tr⟩ := from_root z h
  subst z
  let T := d :: tail
  have size : T.length = 11 := by
    change (3 :: 5 :: 25 :: T).length = 14 at len
    simp only [List.length_cons] at len
    omega
  have small : ∀ m ∈ T, m < 256 :=
    fun m hm => bd m (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 (List.mem_cons_of_mem 25 hm)))
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := by
    intro m hm
    have le := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail sorted))).1 m hm
    exact row_mono (by decide : 25 < 256) (small m hm) le
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::5::25::T) = 7 + cost 8 T := by
    rw [cost_cons,cost_cons,cost_cons, show pc 8 3 = 2 by decide,show pc 8 5 = 2 by decide,
      show pc 8 25 = 3 by decide]
    omega
  rw [total] at cap
  have sum : 40 ≤ cost 8 (3::5::25::T) := by rw [total];omega
  have q := first_col_full _ sum cols
  rw [countCol_sum,sm_cons,sm_cons,sm_cons,← countCol_sum,show bit 3 0 = 1 by decide,
    show bit 5 0 = 1 by decide,show bit 25 0 = 1 by decide] at q
  apply extract_pair T (by omega)
  intro m hm hm0
  have w := each m hm
  have lb := lower m hm
  have weight : pc 8 m = 3 := by omega
  exact b_member ⟨m,small m hm⟩ weight hm0
    (tr 3 5 m ((((List.singleton_sublist.mpr hm).cons 25).cons_cons 5).cons_cons 3))

end Phase73
