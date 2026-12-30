module
public import GraphDegree
public import GraphEdges
public import Unique25
@[expose] public section


/-!
A necessary cover of the marked 3,5,25,41,50 paths by 7 * 20 * 35
graph choices. No minimum or exterior result is assumed. The cover is
a superset; the graph choices are NOT asserted to all give legal paths.
Masks retain their original column labels and are sorted back into
the actual order of the 12 distinct equal-weight rows before use.
-/
namespace Review73
open Phase72 Phase73 Scope73 Z15Review71 Phase72.DM

def poolA : List Nat := [73,81,97,137,145,161,193]
def poolBC (j : Nat) := if j = 1 then [26,42,74,82,98,138,146,162,194]
  else [28,44,52,76,84,100,140,148,164,196]

def available (a j : Nat) := (poolBC j).filter fun m =>
  decide (m / 8 ∉ [25/8,41/8,a/8])

def selectK : List Nat → Nat → List (List Nat)
  | [], n => if n = 0 then [[]] else []
  | _::_, 0 => [[]]
  | x::L, k+1 => ((selectK L k).map (x :: ·)) ++ selectK L (k+1)

theorem ordered_sub {L P : List Nat} (h : L ⊆ P)
    (o : L.Pairwise (· < ·)) (p : P.Pairwise (· < ·)) : L.Sublist P := by
  induction P generalizing L with
  | nil =>
    cases L with
    | nil => exact .refl _
    | cons x L => exact False.elim (List.not_mem_nil (h List.mem_cons_self))
  | cons a P ih =>
    obtain ⟨hd,pt⟩ := List.pairwise_cons.mp p
    cases L with
    | nil => exact List.nil_sublist _
    | cons x L =>
      obtain ⟨hh,ot⟩ := List.pairwise_cons.mp o
      by_cases e : x = a
      · subst x
        apply List.Sublist.cons_cons
        apply ih _ ot pt
        intro m hm
        rcases List.mem_cons.mp (h (List.mem_cons_of_mem a hm)) with eq|mem
        · exact False.elim ((Nat.ne_of_lt (hh m hm)) eq.symm)
        · exact mem
      · have lt := hd x ((List.mem_cons.mp (h List.mem_cons_self)).resolve_left e)
        apply List.Sublist.cons
        apply ih _ o pt
        intro m hm
        rcases List.mem_cons.mp (h hm) with eq|mem
        · subst m
          rcases List.mem_cons.mp hm with eq|mem
          · omega
          · have := hh a mem
            omega
        · exact mem

theorem select_cover {P L : List Nat} (n : Nat) (sub : L.Sublist P)
    (size : L.length = n) : L ∈ selectK P n := by
  subst n
  induction sub with
  | slnil => decide
  | @cons l L a sub ih =>
    cases l with
    | nil => simp [selectK]
    | cons x l => rw [List.length_cons,selectK]; exact List.mem_append_right _ ih
  | @cons_cons l L a sub ih =>
    rw [List.length_cons,selectK]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l,ih,rfl⟩)

theorem pool_order (a j : Nat) : (available a j).Pairwise (· < ·) := by
  unfold available poolBC
  apply List.Pairwise.filter
  split <;> decide +kernel

theorem member_color : ∀ m : Fin 256, 50 < m.val → pc 8 m.val = 3 →
    bit m.val 0 + bit m.val 1 + bit m.val 2 ≤ 1 →
    (m.val.testBit 0 = true → m.val ∈ poolA) ∧
    ∀ j ∈ [1,2], m.val.testBit j = true → m.val ∈ poolBC j := by decide +kernel

def sumRows (A B C : List Nat) (j : Nat) := countCol A j + countCol B j + countCol C j
def recover (A B C : List Nat) :=
  let u := fun j => if sumRows A B C j = 4 then 2^j else 0
  u 3 + u 4 + u 5 + u 6 + u 7

def restore (a : Nat) (B C : List Nat) :=
  let A := [25,41,a]
  let B' := 50::B
  let s := recover A B' C
  (A ++ B' ++ C ++ [s]).mergeSort (fun i j => decide (i ≤ j))

theorem put_bits : ∀ s : Fin 256, s.val &&& 7 = 0 →
    (if s.val.testBit 3 then 8 else 0) + (if s.val.testBit 4 then 16 else 0) +
    (if s.val.testBit 5 then 32 else 0) + (if s.val.testBit 6 then 64 else 0) +
    (if s.val.testBit 7 then 128 else 0) = s.val := by decide +kernel

theorem recover_special (T : List Nat) (g : GraphCounts T) (s : Nat)
    (eq : (T.filter fun m => (m &&& 7) == 0) = [s]) :
    recover (classRows T 0) (classRows T 1) (classRows T 2) = s := by
  obtain ⟨v,e,_,b,hi,r⟩ := graph_degree T g
  rw [eq] at e
  have ve : s = v := (List.cons.inj e).1
  subst v
  have part (j : Nat) (lo : 3 ≤ j) (up : j < 8) :
      sumRows (classRows T 0) (classRows T 1) (classRows T 2) j = 4 ↔
        s.testBit j = true := (r j lo up).2.symm
  simp only [recover,part 3 (by decide) (by decide),part 4 (by decide) (by decide),
    part 5 (by decide) (by decide), part 6 (by decide) (by decide),part 7 (by decide) (by decide)]
  exact put_bits ⟨s,b⟩ hi

theorem graph4900 (U : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::U)) 14 [] rowPool 40 = true) :
    ∃ a ∈ poolA, ∃ B ∈ selectK (available a 1) 3,
      ∃ C ∈ selectK (available a 2) 4, restore a B C = 25::41::50::U := by
  let T := 25::41::50::U
  have g := graph_counts (41::50::U) h
  have nd := path_nodup (41::50::U) h
  have ord : RowSorted T := rowSorted_tail (rowSorted_tail (from_root _ h).2.1)
  have strict : T.Pairwise (· < ·) := by
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.and ord (List.Pairwise.tail (List.Pairwise.tail nd)))
    intro i j hi hj h
    have e := (rowKey_le (g.bd i hi) (g.bd j hj)).mp h.1
    rw [g.wt i hi,g.wt j hj] at e
    have ne := h.2
    omega
  have gt : ∀ m ∈ U, 50 < m :=
    (List.pairwise_cons.mp (List.Pairwise.tail (List.Pairwise.tail strict))).1
  have incl : U ⊆ T := fun _ hm =>
    List.mem_cons_of_mem 25 (List.mem_cons_of_mem 41 (List.mem_cons_of_mem 50 hm))
  have per (m : Nat) (hm : m ∈ U) :
      (m.testBit 0 = true → m ∈ poolA) ∧
        ∀ j ∈ [1,2], m.testBit j = true → m ∈ poolBC j :=
    member_color ⟨m,g.bd m (incl hm)⟩ (gt m hm) (g.wt m (incl hm)) (g.low m (incl hm))
  have aa : classRows T 0 = 25::41::classRows U 0 := by
    rfl
  have bb : classRows T 1 = 50::classRows U 1 := by
    rfl
  have cc : classRows T 2 = classRows U 2 := by
    rfl
  have la : (classRows U 0).length = 1 := by
    have z : (classRows T 0).length = 3 := g.sizeA
    rw [aa,List.length_cons,List.length_cons] at z
    omega
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp la
  have am : a ∈ classRows U 0 := by rw [ha]; simp
  obtain ⟨u0,v0⟩ := List.mem_filter.mp am
  have pa := (per a u0).1 v0
  rw [ha] at aa
  have fits (j : Nat) (hj : j ∈ [1,2]) : classRows U j ⊆ available a j := by
    intro m hm
    obtain ⟨u,v⟩ := List.mem_filter.mp hm
    apply List.mem_filter.mpr
    refine ⟨(per m u).2 j hj v,decide_eq_true ?_⟩
    have inc : m / 8 ∈ edgeList T j :=
      List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨incl u,v⟩,rfl⟩
    have dis := (List.nodup_append.mp (graph_edges T g j hj).1).2.2
    intro bad
    have em : m / 8 ∈ edgeList T 0 := by rw [edgeList,aa]; exact bad
    exact dis _ em _ inc rfl
  have sortedU : U.Pairwise (· < ·) := strict.tail.tail.tail
  have sub (j : Nat) (hj : j ∈ [1,2]) : (classRows U j).Sublist (available a j) :=
    ordered_sub (fits j hj) (sortedU.filter _) (pool_order a j)
  have lb : (classRows U 1).length = 3 := by
    have z : (classRows T 1).length = 4 := g.sizeB
    rw [bb,List.length_cons] at z
    omega
  have lc : (classRows U 2).length = 4 := cc ▸ g.sizeC
  refine ⟨a,pa,classRows U 1,select_cover 3 (sub 1 (by decide)) lb,
    classRows U 2, select_cover 4 (sub 2 (by decide)) lc,?_⟩
  obtain ⟨s,eq,p⟩ := g.split
  have recs := recover_special T g s eq
  change (classRows T 0 ++ classRows T 1 ++ classRows T 2 ++ [s]).Perm T at p
  rw [aa,bb,cc] at p recs
  let W := [25,41,a] ++ (50::classRows U 1) ++ classRows U 2 ++ [s]
  let cmp := fun i j : Nat => decide (i ≤ j)
  have tr : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total
  have sorted : (W.mergeSort cmp).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort tr tot W).imp (fun q => of_decide_eq_true q)
  simp only [restore,recs]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    sorted (strict.imp (fun lt => Nat.le_of_lt lt)) ((List.mergeSort_perm W cmp).trans p)

end Review73
#print axioms Review73.graph4900
