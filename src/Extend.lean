module
public import Budget
@[expose] public section


/-! A reference search for the exterior columns. Membership in a pool
    records eligibility, not the number of copies that can still be used.
    The first filter checks all old triples. After a new column is chosen,
    only triples containing it need to be tested. -/
namespace Phase72
open Z15Review71

def Quad (U : List Nat) : Prop :=
  ∀ a b c d : Nat, [a,b,c,d].Sublist U → pc 14 (a &&& b &&& c &&& d) ≤ 3

def colPool := (List.range 16384).filter (fun m => decide (9 ≤ pc 14 m))

def checkPairs (f : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (f x) && checkPairs f xs

theorem checkPairs_iff (f : Nat → Nat → Bool) (L : List Nat) :
    checkPairs f L = true ↔ ∀ a b, [a,b].Sublist L → f a b = true := by
  induction L with
  | nil => simp [checkPairs]
  | cons x L ih =>
    rw [checkPairs,Bool.and_eq_true,List.all_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ a b h
      rcases List.sublist_cons_iff.mp h with sub | ⟨t,eq,sub⟩
      · exact tail a b sub
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact head b (List.singleton_sublist.mp sub)
    · intro h
      exact ⟨fun b hb => h x b (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hb)),
        fun a b sub => h a b (sub.cons x)⟩

def checkTriples (f : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => checkPairs (f x) xs && checkTriples f xs

theorem checkTriples_iff (f : Nat → Nat → Nat → Bool) (L : List Nat) :
    checkTriples f L = true ↔ ∀ a b c, [a,b,c].Sublist L → f a b c = true := by
  induction L with
  | nil => simp [checkTriples]
  | cons x L ih =>
    rw [checkTriples,Bool.and_eq_true,checkPairs_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ a b c h
      rcases List.sublist_cons_iff.mp h with sub | ⟨t,eq,sub⟩
      · exact tail a b c sub
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact head b c sub
    · intro h
      exact ⟨fun b c sub => h x b c (List.cons_sublist_cons.mpr sub),
        fun a b c sub => h a b c (sub.cons x)⟩

def compatible (P : List Nat) (d : Nat) : Bool :=
  checkTriples (fun a b c => decide (pc 14 (a &&& b &&& c &&& d) ≤ 3)) P

theorem compatible_iff (P : List Nat) (d : Nat) :
    compatible P d = true ↔
      ∀ a b c, [a,b,c].Sublist P → pc 14 (a &&& b &&& c &&& d) ≤ 3 := by
  simp only [compatible,checkTriples_iff,decide_eq_true_eq]

def afterCol (P : List Nat) (m : Nat) (pool : List Nat) : List Nat :=
  pool.filter (fun d => decide (colKey m ≤ colKey d) &&
    checkPairs (fun a b => decide (pc 14 (a &&& b &&& m &&& d) ≤ 3)) P)

theorem afterCol_iff (P : List Nat) (m d : Nat) (pool : List Nat) :
    d ∈ afterCol P m pool ↔ d ∈ pool ∧ colKey m ≤ colKey d ∧
      ∀ a b, [a,b].Sublist P → pc 14 (a &&& b &&& m &&& d) ≤ 3 := by
  simp only [afterCol,List.mem_filter,Bool.and_eq_true,checkPairs_iff,decide_eq_true_eq]

/-- The running lower bound saturates at zero. A candidate may be chosen
    again when it has the same key and remains compatible. -/
def extendReady : Nat → List Nat → List Nat → Nat → Bool
  | 0, _, _, need => decide (need = 0)
  | n+1, P, pool, need =>
    pool.any (fun m => decide (need ≤ pc 14 m * (n+1)) &&
      extendReady n (P ++ [m]) (afterCol P m pool) (need - pc 14 m))

def extend (n : Nat) (P pool : List Nat) (need : Nat) : Bool :=
  extendReady n P (pool.filter (compatible P)) need

theorem extendReady_complete (P U pool : List Nat) (s : ColSorted U)
    (b : ∀ u ∈ U, u < 16384) (allowed : ∀ u ∈ U, u ∈ pool)
    (q : Quad (P ++ U)) (need : Nat) (h : need ≤ cost 14 U) :
    extendReady U.length P pool need = true := by
  induction U generalizing P pool need with
  | nil =>
    have h0 : need ≤ 0 := h
    simp only [List.length_nil,extendReady,decide_eq_true_eq]
    omega
  | cons m U ih =>
    rw [List.length_cons,extendReady,List.any_eq_true]
    refine ⟨m, allowed _ List.mem_cons_self, ?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨extend_budget m U need s b h,?_⟩
    apply ih (P ++ [m]) (afterCol P m pool) (colSorted_tail s)
      (fun d hd => b d (List.mem_cons_of_mem m hd))
    · intro d hd
      refine (afterCol_iff P m d pool).mpr ⟨allowed _ (List.mem_cons_of_mem m hd),
        (List.pairwise_cons.mp s).1 d hd,?_⟩
      intro a b sub
      exact q a b m d (sub.append ((List.singleton_sublist.mpr hd).cons_cons m))
    · simpa only [List.append_assoc,List.singleton_append] using q
    · rw [cost_cons] at h
      omega

theorem mem_colPool (m : Nat) : m ∈ colPool ↔ m < 16384 ∧ 9 ≤ pc 14 m := by
  simp only [colPool,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem extend_complete (P U : List Nat) (s : ColSorted U)
    (b : ∀ u ∈ U, u < 16384) (lo : ∀ u ∈ U, 9 ≤ pc 14 u)
    (q : Quad (P ++ U)) (need : Nat) (h : need ≤ cost 14 U) :
    extend U.length P colPool need = true := by
  apply extendReady_complete P U _ s b _ q need h
  intro d hd
  refine List.mem_filter.mpr ⟨(mem_colPool d).mpr ⟨b _ hd,lo _ hd⟩,
    (compatible_iff P d).mpr ?_⟩
  intro a b c sub
  exact q a b c d (sub.append (List.singleton_sublist.mpr hd))

end Phase72
