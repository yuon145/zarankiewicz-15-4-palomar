module
public import Force73
@[expose] public section


/-! Saturation at the prefix [3,5,25,41]. If every remaining mask exceeds
56, each row has exactly one of bits 6 and 7. One remaining row must use
bit zero. All arithmetic reductions here concern a single eight-bit mask. -/
namespace Phase73
open Phase72 Z15Review71 Phase72.DM

theorem sm_tight (L : List Nat) (f g : Nat → Nat)
    (point : ∀ j ∈ L, f j ≤ g j) (rev : sm L g ≤ sm L f) :
    ∀ j ∈ L, f j = g j := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h := point a List.mem_cons_self
    have rest := fun j hj => point j (List.mem_cons_of_mem a hj)
    have v := sm_mono (L := L) (f := f) (g := g) rest
    rw [sm_cons,sm_cons] at rev
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    · exact ih rest (by omega) j hj

theorem high_needed : ∀ m : Fin 256, 56 < m.val → pc 8 m.val = 3 →
    1 ≤ bit m.val 6 + bit m.val 7 := by decide +kernel

theorem six_colors : ∀ m : Fin 256, 56 < m.val → pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) → bit m.val 6 + bit m.val 7 = 1 →
    m.val.testBit 0 = true → m.val ∈ [73,81,97,137,145,161] := by decide +kernel

theorem tail_colors (T : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::T)) 14 [] rowPool 40 = true)
    (hi : ∀ m ∈ T, 56 < m) :
    T.length = 10 ∧ (∀ m ∈ T, m < 256 ∧ pc 8 m = 3 ∧
      5 ≤ pc 8 (3 ||| 5 ||| m) ∧ DM.bit m 6 + DM.bit m 7 = 1) ∧
    (∀ k, k < 8 → countCol (3::5::25::41::T) k = 5) ∧
    (∃ a S, (a::S).Perm T ∧ a ∈ [73,81,97,137,145,161]) := by
  obtain ⟨len,sorted,bd,cols,cap,tr⟩ := from_root _ h
  have size : T.length = 10 := by simp only [List.length_cons] at len; omega
  have sub : T.Sublist (3::5::25::41::T) :=
    List.sublist_append_right [3,5,25,41] T
  have small : ∀ m ∈ T, m < 256 := fun m hm => bd m (sub.subset hm)
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := by
    intro m hm
    have le := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail
      (rowSorted_tail sorted)))).1 m hm
    exact row_mono (by decide : 41 < 256) (small m hm) le
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::5::25::41::T) = 10 + cost 8 T := by
    rw [cost_cons,cost_cons,cost_cons,cost_cons, show pc 8 3 = 2 by decide,
      show pc 8 5 = 2 by decide, show pc 8 25 = 3 by decide, show pc 8 41 = 3 by decide]
    omega
  rw [total] at cap
  have weigh (m : Nat) (hm : m ∈ T) : pc 8 m = 3 := by
    have := lower m hm
    have := each m hm
    omega
  have full (k : Nat) (hk : k < 8) : countCol (3::5::25::41::T) k = 5 := by
    apply sm_tight (List.range 8) (countCol (3::5::25::41::T)) (fun _ => 5)
      (fun j hj => cols j (List.mem_range.mp hj)) _ k (List.mem_range.mpr hk)
    rw [sm_const,List.length_range,← col_total,total]
    omega
  have lim (k : Nat) (hk : k < 8) : countCol T k ≤ 5 :=
    Nat.le_trans (List.Sublist.length_le (sub.filter _)) (cols k hk)
  have single (m : Nat) (hm : m ∈ T) : bit m 6 + bit m 7 = 1 := by
    symm
    apply sm_tight T (fun _ => 1) (fun j => bit j 6 + bit j 7)
      (fun j hj => high_needed ⟨j,small j hj⟩ (hi j hj) (weigh j hj)) _ m hm
    rw [sm_const,size,sm_add,← countCol_sum,← countCol_sum]
    have := lim 6 (by decide)
    have := lim 7 (by decide)
    omega
  have triple (m : Nat) (hm : m ∈ T) : 5 ≤ pc 8 (3 ||| 5 ||| m) :=
    tr 3 5 m (((((List.singleton_sublist.mpr hm).cons 41).cons 25).cons_cons 5).cons_cons 3)
  refine ⟨size,fun m hm => ⟨small m hm,weigh m hm,triple m hm,single m hm⟩,full,?_⟩
  have c0 := full 0 (by decide)
  rw [countCol_sum,sm_cons,sm_cons,sm_cons,sm_cons,← countCol_sum,
    show bit 3 0 = 1 by decide,show bit 5 0 = 1 by decide,
    show bit 25 0 = 1 by decide,show bit 41 0 = 1 by decide] at c0
  let p := fun m : Nat => m.testBit 0
  have num : (T.filter p).length = 1 := by change countCol T 0 = 1; omega
  have perm := List.filter_append_perm p T
  cases e : T.filter p with
  | nil => simp [e] at num
  | cons m S =>
    obtain ⟨hm,hp⟩ := List.mem_filter.mp (show m ∈ T.filter p by rw [e]; simp)
    rw [e] at perm
    exact ⟨m,S ++ T.filter (fun x => !p x),perm,six_colors ⟨m,small m hm⟩ (hi m hm)
      (weigh m hm) (triple m hm) (single m hm) hp⟩

end Phase73
