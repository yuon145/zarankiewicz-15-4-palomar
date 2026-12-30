module
public import Color73
public import Distinct73
public import Pair5
@[expose] public section

/-! A three-column load bound forces a permutation witness for the fifth mask. -/
namespace Phase73
open Phase72 Z15Review71 Phase72.DM

def tags := [73,81,97,137,145,161]
def neighbors := [74,76,82,84,98,100,138,140,146,148,162,164]
def top (a : Nat) : Nat := if a < 128 then 6 else 7
def exc (a : Nat) : Nat :=
  if a = 97 then 82 else if a = 161 then 146 else if a < 128 then 98 else 162

theorem tag_facts : ∀ a ∈ tags, top a < 8 ∧ exc a ∈ neighbors ∧ exc a + 2 ∈ neighbors ∧
    bit a 1 = 0 ∧ bit a 2 = 0 ∧ bit a (top a) = 1 ∧ bit 3 (top a) = 0 ∧
    bit 5 (top a) = 0 ∧ bit 25 (top a) = 0 ∧ bit 41 (top a) = 0 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem load_test : ∀ a ∈ tags, ∀ m : Fin 256, pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) → bit m.val 6 + bit m.val 7 = 1 →
    5 ≤ pc 8 (3 ||| a ||| m.val) → 5 ≤ pc 8 (5 ||| a ||| m.val) →
    good5 a m.val ≠ true →
    bit m.val 1 + bit m.val 2 + bit m.val (top a) ≤ 1 +
      (if m.val = exc a then 1 else 0) + (if m.val = exc a + 2 then 1 else 0) := by
  decide +kernel

theorem sm_count73 (L : List Nat) (m : Nat) :
    sm L (fun x => if x = m then 1 else 0) = L.count m := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [sm_cons,ih,List.count_cons,Nat.add_comm]
    simp only [beq_iff_eq]

theorem pair5_needed (T : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::T)) 14 [] rowPool 40 = true)
    (hi : ∀ m ∈ T, 56 < m) :
    ∃ a b V, (a::b::V).Perm T ∧ P5 a b := by
  obtain ⟨size,types,cap,a,S,p,ha⟩ := tail_colors T h hi
  have tr := (from_root _ h).2.2.2.2.2
  have right := right_pairs T a S p tr types ha
  obtain ⟨hk,hu,hv,h1,h2,hk1,k3,k5,k25,k41⟩ := tag_facts a ha
  have eq (j : Nat) (hj : j < 8) :
      5 = bit 3 j + (bit 5 j + (bit 25 j + (bit 41 j + (bit a j + countCol S j)))) := by
    have eqT : countCol T j = countCol (a::S) j := (p.symm.filter _).length_eq
    have hh := (cap j hj).symm
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,sm_cons,← countCol_sum,eqT,
        countCol_sum,sm_cons,← countCol_sum] at hh
    exact hh
  have q1 := eq 1 (by decide)
  have q2 := eq 2 (by decide)
  have qk := eq (top a) hk
  change 5 = 1 + (0 + (0 + (0 + (bit a 1 + countCol S 1)))) at q1
  change 5 = 0 + (1 + (0 + (0 + (bit a 2 + countCol S 2)))) at q2
  rw [h1] at q1
  rw [h2] at q2
  rw [k3,k5,k25,k41,hk1] at qk
  have dedup (b : Nat) (hb : b ∈ neighbors) : S.count b ≤ 1 := by
    have single := no_dup_color T tr b hb
    rw [← p.count_eq b,List.count_cons] at single
    omega
  have su := dedup _ hu
  have sv := dedup _ hv
  have len := p.length_eq
  rw [List.length_cons,size] at len
  by_cases ex : ∃ b ∈ S, good5 a b = true
  · obtain ⟨b,hb,good⟩ := ex
    exact ⟨a,b,S.erase b,((List.perm_cons_erase hb).symm.cons a).trans p,
      good5_implies a b good⟩
  · have bound := sm_mono (L := S)
      (f := fun m => bit m 1 + bit m 2 + bit m (top a))
      (g := fun m => 1 + (if m = exc a then 1 else 0) + (if m = exc a + 2 then 1 else 0))
      (by
        intro m hm
        obtain ⟨bd,w,trm,col⟩ := types m (p.subset (List.mem_cons_of_mem a hm))
        exact load_test a ha ⟨m,bd⟩ w trm col (right m hm).1 (right m hm).2
          (fun yes => ex ⟨m,hm,yes⟩))
    rw [sm_add,sm_add,← countCol_sum,← countCol_sum,← countCol_sum,sm_add,sm_add,
        sm_const,sm_count73,sm_count73] at bound
    omega

end Phase73
