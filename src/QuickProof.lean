module
public import QuickProjection
@[expose] public section


/-! The cached tables are indexed by subsets of the 14 remaining rows.
The singles and pairs tables describe legality against one and two
previously selected columns. The triples table also enforces initial
weight and the ordering constraints on previously selected exterior
columns. Updates test the intersection with the new column, reusing
the previous table at the next smaller arity. -/
namespace Quick74
open Phase72 Review73 Z15Review71

theorem pair_snoc (a b : Nat) (P : List Nat) (x : Nat) :
    [a,b].Sublist (P ++ [x]) ↔ [a,b].Sublist P ∨ b = x ∧ a ∈ P := by
  rw [← List.reverse_sublist,List.reverse_append]
  change [b,a].Sublist (x :: P.reverse) ↔ _
  rw [List.sublist_cons_iff]
  have e : [b,a].Sublist P.reverse ↔ [a,b].Sublist P := by simp [List.sublist_reverse_iff]
  simp [e,List.singleton_sublist,and_assoc,exists_and_left]

theorem triple_snoc (a b c : Nat) (P : List Nat) (x : Nat) :
    [a,b,c].Sublist (P ++ [x]) ↔ [a,b,c].Sublist P ∨ c = x ∧ [a,b].Sublist P := by
  rw [← List.reverse_sublist,List.reverse_append]
  change [c,b,a].Sublist (x :: P.reverse) ↔ _
  rw [List.sublist_cons_iff]
  have e : [c,b,a].Sublist P.reverse ↔ [a,b,c].Sublist P := by simp [List.sublist_reverse_iff]
  have f : [b,a].Sublist P.reverse ↔ [a,b].Sublist P := by simp [List.sublist_reverse_iff]
  simp [e,f,and_assoc,exists_and_left]

def Valid (P : List Nat) (s : State) : Prop :=
  (∀ i, i < 16384 → (s.singles.testBit i = true ↔ ∀ a ∈ P, pc 14 (a &&& i) < 4)) ∧
  (∀ i, i < 16384 → (s.pairs.testBit i = true ↔
    ∀ a b, [a,b].Sublist P → pc 14 (a &&& b &&& i) < 4)) ∧
  (∀ i, s.triples.testBit i = true → i < 16384)

theorem valid_seed : Valid [] seed := by
  unfold Valid seed
  simp only [fastGE_spec,atLeast,band_hi,all14,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  simp
  exact fun _ h _ => h

theorem valid_insert (P : List Nat) (s : State) (x : Nat) (v : Valid P s) :
    Valid (P ++ [x]) (insert s x) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change (s.singles &&& project x (fastLT 4)).testBit i = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,v.1 i hi,project_spec _ _ _ hi,
      fastLT_spec,lessThan,band_lo]
    have lt := Nat.lt_of_le_of_lt (Nat.and_le_right (n := x)) hi
    simp only [lt,true_and,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨p,q⟩ a (ha|rfl)
      · exact p a ha
      · exact q
    · intro h
      exact ⟨fun a ha => h a (.inl ha),h x (.inr rfl)⟩
  · intro i hi
    change (s.pairs &&& project x s.singles).testBit i = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,v.2.1 i hi,project_spec _ _ _ hi,
      v.1 _ (Nat.lt_of_le_of_lt Nat.and_le_right hi)]
    simp only [pair_snoc,Nat.and_assoc]
    constructor
    · rintro ⟨p,q⟩ a b (ha|⟨rfl,hb⟩)
      · exact p a b ha
      · exact q a hb
    · intro h
      exact ⟨fun a b ha => h a b (.inl ha),fun a ha => h a x (.inr ⟨rfl,ha⟩)⟩
  · intro i hi
    change (s.triples &&& project x s.pairs).testBit i = true at hi
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    exact v.2.2 i hi.1

theorem valid_advance (P : List Nat) (s : State) (x : Nat) (v : Valid P s) :
    Valid (P ++ [x]) (advance s x) := by
  have ins := valid_insert P s x v
  refine ⟨ins.1,ins.2.1,?_⟩
  intro i hi
  change ((insert s x).triples &&& orderQ x).testBit i = true at hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  exact ins.2.2 i hi.1

theorem initial_bit (P : List Nat) (i : Nat) :
    (initial P).testBit i = true ↔ i < 16384 ∧ 9 ≤ pc 14 i ∧
      ∀ a b c, [a,b,c].Sublist P → pc 14 (a &&& b &&& c &&& i) < 4 := by
  simp only [initial,foldTriples_spec,atLeast,band_hi,belowFour,band_lt]
  by_cases h : i < 16384 <;> simp [h]

theorem initial_insert (P : List Nat) (s : State) (x : Nat) (v : Valid P s)
    (old : s.triples = initial P) : (insert s x).triples = initial (P ++ [x]) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change (s.triples &&& project x s.pairs).testBit i = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,old,initial_bit,initial_bit]
  by_cases h : i < 16384
  · rw [project_spec _ _ _ h,v.2.1 _ (Nat.lt_of_le_of_lt Nat.and_le_right h)]
    simp only [h,true_and,triple_snoc,Nat.and_assoc,and_assoc]
    constructor
    · rintro ⟨w,p,q⟩
      refine ⟨w,?_⟩
      rintro a b c (h|⟨rfl,h⟩)
      · exact p a b c h
      · exact q a b h
    · rintro ⟨w,p⟩
      exact ⟨w,fun a b c ha => p a b c (.inl ha), fun a b ha => p a b x (.inr ⟨rfl,ha⟩)⟩
  · simp [h]

theorem start_spec (P : List Nat) : Valid P (start P) ∧ (start P).triples = initial P := by
  suffices go : ∀ Q : List Nat, Valid Q.reverse (start Q.reverse) ∧
      (start Q.reverse).triples = initial Q.reverse by simpa using go P.reverse
  intro Q
  induction Q with
  | nil =>
    refine ⟨valid_seed,?_⟩
    simp [start,seed,initial,foldTriples,fastGE_spec]
  | cons x Q ih =>
    rw [List.reverse_cons]
    have step : start (Q.reverse ++ [x]) = insert (start Q.reverse) x := by
      rw [start,List.foldl_append]; rfl
    rw [step]
    exact ⟨valid_insert _ _ _ ih.1,initial_insert _ _ _ ih.1 ih.2⟩

theorem advance_eq (P : List Nat) (s : State) (x : Nat) (v : Valid P s) :
    (advance s x).triples = Review73.next P x s.triples := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [advance,insert,orderQ_eq,Review73.next,foldPairs_spec,Nat.testBit_and,
    Bool.and_eq_true,belowFour,band_lt]
  by_cases h : i < 16384
  · rw [project_spec _ _ _ h,v.2.1 _ (Nat.lt_of_le_of_lt Nat.and_le_right h)]
    simp only [h,true_and,Nat.and_assoc]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  · simp [show s.triples.testBit i ≠ true from fun a => h (v.2.2 i a)]

theorem verify_eq (n : Nat) (P : List Nat) (s : State) (need : Nat) (t : Cert)
    (v : Valid P s) : verifyT n s need t = verify n P s.triples need t := by
  induction n generalizing P s need t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | node ks =>
      rw [verifyT,verify,fastGE_spec]
      refine congrArg (fun b => _ && b) (List.all_congr rfl ?_)
      intro e
      rw [ih _ _ _ _ (valid_advance P s e.1 v),advance_eq P s e.1 v]

theorem tested_eq (U P : List Nat) (need : Nat) (t : Cert) :
    tested U P need t = certified U P need t := by
  rw [tested,certified,verify_eq _ _ _ _ _ (start_spec P).1,(start_spec P).2]

theorem sound (U P : List Nat) (need : Nat) (t : Cert)
    (v : tested U P need t = true) : fastFinish U = false :=
  cert_sound U P need t ((tested_eq U P need t).symm.trans v)

end Quick74
#print axioms Quick74.sound
