module
public import Color73
@[expose] public section


/-! From a successful marked interior path starting with 3,5,25, partition
the last twelve rows by their low bit. Each row in a low class is an edge
on the five high columns, and only one row has no low bit.
The column degree sums determine this last row. -/
namespace Review73
open Phase72 Phase73 Z15Review71 Phase72.DM

def classRows (T : List Nat) (j : Nat) := T.filter (fun m => m.testBit j)

structure GraphCounts (T : List Nat) : Prop where
  bd : ∀ m ∈ T, m < 256
  wt : ∀ m ∈ T, pc 8 m = 3
  tr : Triple (3 :: 5 :: T)
  cap : ∀ j, j < 8 → countCol (3 :: 5 :: T) j = 5
  low : ∀ m ∈ T, bit m 0 + bit m 1 + bit m 2 ≤ 1
  sizeA : (classRows T 0).length = 3
  sizeB : (classRows T 1).length = 4
  sizeC : (classRows T 2).length = 4
  special : (T.filter fun m => (m &&& 7) == 0).length = 1
  split : ∃ s, (T.filter fun m => (m &&& 7) == 0) = [s] ∧
    (classRows T 0 ++ classRows T 1 ++ classRows T 2 ++ [s]).Perm T

theorem low_bit_limit : ∀ m : Fin 256, pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) →
    bit m.val 0 + bit m.val 1 + bit m.val 2 ≤ 1 := by decide +kernel

theorem high_iff : ∀ m : Fin 256,
    ((!m.val.testBit 2 && !m.val.testBit 1) && !m.val.testBit 0) =
      ((m.val &&& 7) == 0) := by decide +kernel

theorem color_perm (T : List Nat) (bd : ∀ m ∈ T, m < 256)
    (low : ∀ m ∈ T, bit m 0 + bit m 1 + bit m 2 ≤ 1) :
    (classRows T 0 ++ classRows T 1 ++ classRows T 2 ++
      T.filter (fun m => (m &&& 7) == 0)).Perm T := by
  let A := fun m : Nat => m.testBit 0
  let B := fun m : Nat => m.testBit 1
  let C := fun m : Nat => m.testBit 2
  let U := T.filter (fun m => !A m)
  let V := U.filter (fun m => !B m)
  have p := List.filter_append_perm A T
  have q := List.filter_append_perm B U
  have r := List.filter_append_perm C V
  have pb : U.filter B = classRows T 1 := by
    unfold U
    rw [List.filter_filter]
    apply List.filter_congr
    intro m hm
    have h := low m hm
    simp only [bit] at h
    simp only [A,B]
    cases a : m.testBit 0 <;> cases b : m.testBit 1 <;> simp_all [bit] <;> omega
  have pc : V.filter C = classRows T 2 := by
    unfold V U
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro m hm
    have h := low m hm
    simp only [bit] at h
    simp only [A,B,C]
    cases a : m.testBit 0 <;> cases b : m.testBit 1 <;> cases c : m.testBit 2 <;> simp_all [bit]
  have ps : V.filter (fun m => !C m) = T.filter (fun m => (m &&& 7) == 0) := by
    unfold V U
    rw [List.filter_filter,List.filter_filter]
    exact List.filter_congr fun m hm => high_iff ⟨m,bd m hm⟩
  have all := ((List.Perm.append_left (T.filter A) ((r.append_left _).trans q)).trans p)
  rw [pb,pc,ps] at all
  simpa only [List.append_assoc,classRows,A] using all

theorem graph_counts (tail : List Nat)
    (h : go (fun L => decide (L = 3::5::25::tail)) 14 [] rowPool 40 = true) :
    GraphCounts (25::tail) := by
  let T := 25::tail
  obtain ⟨len,sorted,b,cols,cap,tr⟩ := from_root (3::5::T) h
  have size : T.length = 12 := by simp only [List.length_cons] at len; omega
  have bd : ∀ m ∈ T, m < 256 := fun m hm =>
    b m (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 hm))
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := by
    intro m hm
    rcases List.mem_cons.mp hm with eq|hs
    · subst m; decide
    · exact row_mono (by decide : 25 < 256) (bd m (List.mem_cons_of_mem 25 hs))
        ((List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail sorted))).1 m hs)
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::5::T) = 4 + cost 8 T := by
    rw [cost_cons,cost_cons,show pc 8 3 = 2 by decide,show pc 8 5 = 2 by decide]
    omega
  have wt : ∀ m ∈ T, pc 8 m = 3 := by
    intro m hm
    have := lower m hm
    have := each m hm
    omega
  have full (k : Nat) (hk : k < 8) : countCol (3::5::T) k = 5 := by
    apply sm_tight (List.range 8) (countCol (3::5::T)) (fun _ => 5)
      (fun j hj => cols j (List.mem_range.mp hj)) _ k (List.mem_range.mpr hk)
    rw [sm_const,List.length_range,← col_total,total]
    omega
  have low : ∀ m ∈ T, bit m 0 + bit m 1 + bit m 2 ≤ 1 := by
    intro m hm
    exact low_bit_limit ⟨m,bd m hm⟩ (wt m hm)
      (tr 3 5 m (((List.singleton_sublist.mpr hm).cons_cons 5).cons_cons 3))
  have count (j : Nat) (hj : j < 8) : bit 3 j + (bit 5 j + (classRows T j).length) = 5 := by
    have f := full j hj
    rw [countCol_sum,sm_cons,sm_cons,← countCol_sum] at f
    exact f
  have a : (classRows T 0).length = 3 := by
    have h0 := count 0 (by decide)
    change 1 + (1 + (classRows T 0).length) = 5 at h0
    omega
  have b1 : (classRows T 1).length = 4 := by
    have h1 := count 1 (by decide)
    change 1 + (0 + (classRows T 1).length) = 5 at h1
    omega
  have c : (classRows T 2).length = 4 := by
    have h2 := count 2 (by decide)
    change 0 + (1 + (classRows T 2).length) = 5 at h2
    omega
  have perm := color_perm T bd low
  have one : (T.filter fun m => (m &&& 7) == 0).length = 1 := by
    have l := perm.length_eq
    simp only [List.length_append,a,b1,c,size] at l
    omega
  obtain ⟨s,e⟩ := List.length_eq_one_iff.mp one
  rw [e] at perm
  exact ⟨bd,wt,tr,full,low,a,b1,c,one,s,e,perm⟩

end Review73
#print axioms Review73.graph_counts
