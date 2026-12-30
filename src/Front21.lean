module
public import Force21
public import Split19
@[expose] public section

namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

def core21 : List Nat := [3,12,21]
def smallRows21 : List Nat :=
  [26,37,38,41,42,49,50,52,56,69,70,73,74,81,82,84,88,97,98,100,104,112]

theorem small_domain21 : ∀ m : Fin 128, 21 ≤ m.val → pc 8 m.val = 3 →
    m.val ∉ doubles21 → 5 ≤ pc 8 (3 ||| 12 ||| m.val) →
    5 ≤ pc 8 (3 ||| 21 ||| m.val) → 5 ≤ pc 8 (12 ||| 21 ||| m.val) →
    m.val ∈ smallRows21 := by decide +kernel

def follow21 (P : List Nat) (m : Nat) (L : List Nat) :=
  L.filter fun x => decide (m ≤ x) && P.all fun a => decide (5 ≤ pc 8 (a ||| m ||| x))

theorem follow21_mem (P : List Nat) (m : Nat) (S L : List Nat)
    (s : (m::S).Pairwise (· ≤ ·)) (sub : (m::S) ⊆ L) (tr : Triple (P ++ m::S)) :
    S ⊆ follow21 P m L := by
  intro x hx
  rw [follow21,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨sub (List.mem_cons_of_mem m hx), (List.pairwise_cons.mp s).1 x hx,?_⟩
  intro a ha
  exact decide_eq_true (tr a m x ((List.singleton_sublist.mpr ha).append
    ((List.singleton_sublist.mpr hx).cons_cons m)))

inductive AuditTree where
  | done
  | over (k : Nat)
  | improve (W J : List Nat)
  | more (kids : List (Nat × AuditTree))

def validate21 : Nat → List Nat → List Nat → AuditTree → Bool
  | _,P,_,.improve W J =>
    decide (W.Perm P ∧ J.Perm (List.range 8)) &&
      smaller ((W.map (remask J)).map rowKey) (P.map rowKey)
  | _,P,_,.over k => decide (k < 8 ∧ 5 < countCol P k)
  | n,_,_,.done => decide (n = 0)
  | 0,_,_,.more _ => false
  | n+1,P,L,.more kids =>
    (kids.map Prod.fst == L) && kids.all (fun e =>
      validate21 n (P ++ [e.1]) (follow21 P e.1 L) e.2)

def emit21 : Nat → List Nat → AuditTree → List (List Nat)
  | _,P,.done => [P]
  | n+1,P,.more kids => kids.flatMap (fun e => emit21 n (P ++ [e.1]) e.2)
  | _,_,_ => []

theorem smaller_append21 (X Y E F : List Nat) (h : smaller X Y = true) :
    smaller (X ++ E) (Y ++ F) = true := by
  induction X generalizing Y with
  | nil => cases Y <;> simp [smaller] at h
  | cons a X ih =>
    cases Y with
    | nil => simp [smaller] at h
    | cons b Y =>
      simp only [List.cons_append,smaller,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
      exact h.imp_right (fun ⟨e,q⟩ => ⟨e,ih Y q⟩)

theorem audited_prefix (n : Nat) (P S Y L : List Nat) (t : AuditTree)
    (val : validate21 n P L t = true)
    (size : S.length = n) (ord : S.Pairwise (· ≤ ·)) (sub : S ⊆ L)
    (tr : Triple (P ++ S)) (opt : Optimal (P ++ S ++ Y))
    (full : ∀ j, j < 8 → countCol (P ++ S ++ Y) j = 5) :
    P ++ S ∈ emit21 n P t := by
  induction n generalizing P S L t with
  | _ =>
    cases t with
    | done =>
      rw [validate21,decide_eq_true_eq] at val
      have h := List.length_eq_zero_iff.mp (size.trans val)
      rw [h,List.append_nil,emit21]
      exact List.mem_cons_self
    | over k =>
      rw [validate21,decide_eq_true_eq] at val
      have hi := full k val.1
      have lo := val.2
      rw [countCol_sum,sm_append,sm_append] at hi
      rw [countCol_sum] at lo
      omega
    | improve W J =>
      simp only [validate21,Bool.and_eq_true,decide_eq_true_eq] at val
      have no := optimal_relabel _ _ J opt ((val.1.1.append_right S).append_right Y) val.1.2
      apply False.elim
      apply no
      simp only [List.map_append, List.append_assoc]
      exact smaller_append21 _ _ _ _ val.2
    | more kids =>
      first | simp only [validate21,Bool.false_eq_true] at val; done
            | skip
      all_goals
        rename_i n ih
        cases S with
        | nil => simp at size
        | cons m S =>
          rw [validate21,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at val
          have mm := sub List.mem_cons_self
          rw [← val.1,List.mem_map] at mm
          obtain ⟨⟨m',w⟩,hw,ee⟩ := mm
          change m' = m at ee
          subst m'
          rw [emit21,List.mem_flatMap]
          refine ⟨(m,w),hw,?_⟩
          have hh := follow21_mem P m S L ord sub tr
          have app : (P ++ [m]) ++ S = P ++ m :: S := by simp
          rw [← app] at tr opt full ⊢
          exact ih _ _ _ w (val.2 _ hw) (Nat.succ.inj size) (List.pairwise_cons.mp ord).2 hh tr opt full

end Review74
#print axioms Review74.audited_prefix
