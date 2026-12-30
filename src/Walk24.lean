module
public import Structure24
public import Front21
@[expose] public section


/-! A prefix certificate. Every live node emits its current list because
the two sides have variable lengths. Improved representatives may only
prune the leading segment, never the second side. -/
namespace Phase75
open Phase72 Phase73 Review72 Review74 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000

inductive Walk24 where
  | done
  | over (k : Nat)
  | high
  | cut (W J : List Nat)
  | next (kids : List (Nat × Walk24))

def walkValid24 (first : Bool) : Nat → List Nat → List Nat → Walk24 → Bool
  | _,P,_,.cut W J =>
    first && decide (W.Perm P ∧ J.Perm (List.range 8)) &&
      smaller ((W.map (remask J)).map rowKey) (P.map rowKey)
  | _,P,_,.over k => decide (k < 8 ∧ 5 < countCol P k)
  | _,P,_,.high => decide (1 < sm P up24)
  | n,_,_,.done => decide (n = 0)
  | 0,_,_,.next _ => false
  | n+1,P,L,.next kids =>
    (kids.map Prod.fst == L) && kids.all (fun e =>
      walkValid24 first n (P ++ [e.1]) (follow21 P e.1 L) e.2)

def walkOut24 : Nat → List Nat → Walk24 → List (List Nat)
  | _,A,.done => [A]
  | n+1,A,.next kids => A :: kids.flatMap (fun e => walkOut24 n (A ++ [e.1]) e.2)
  | _,_,_ => []

theorem walkSound24 (first : Bool) (n : Nat) (P A S Y L : List Nat) (t : Walk24)
    (val : walkValid24 first n P L t = true)
    (size : S.length ≤ n) (ord : S.Pairwise (· ≤ ·)) (sub : S ⊆ L)
    (tr : Triple (P ++ S)) (opt : first = true → Optimal (P ++ S ++ Y))
    (full : ∀ j, j < 8 → countCol (P ++ S) j ≤ 5)
    (hi : sm (P ++ S) up24 ≤ 1) :
    A ++ S ∈ walkOut24 n A t := by
  induction n generalizing P A S L t with
  | _ =>
    cases t with
    | done =>
      rw [walkValid24,decide_eq_true_eq] at val
      have h := List.length_eq_zero_iff.mp (show S.length = 0 by omega)
      rw [h,List.append_nil,walkOut24]
      exact List.mem_cons_self
    | over k =>
      rw [walkValid24,decide_eq_true_eq] at val
      have a := full k val.1
      have b := val.2
      rw [countCol_sum,sm_append] at a
      rw [countCol_sum] at b
      omega
    | high =>
      rw [walkValid24,decide_eq_true_eq] at val
      rw [sm_append] at hi
      omega
    | cut W J =>
      simp only [walkValid24,Bool.and_eq_true,decide_eq_true_eq] at val
      have no := optimal_relabel _ _ J (opt val.1.1)
        ((val.1.2.1.append_right S).append_right Y) val.1.2.2
      apply False.elim
      apply no
      simp only [List.map_append, List.append_assoc]
      exact smaller_append21 _ _ _ _ val.2
    | next kids =>
      first | simp only [walkValid24,Bool.false_eq_true] at val; done
            | skip
      all_goals
        rename_i n ih
        cases S with
        | nil =>
          rw [List.append_nil,walkOut24]
          exact List.mem_cons_self
        | cons m S =>
          rw [walkValid24,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at val
          have mm := sub List.mem_cons_self
          rw [← val.1,List.mem_map] at mm
          obtain ⟨⟨m',w⟩,hw,ee⟩ := mm
          change m' = m at ee
          subst m'
          rw [walkOut24,List.mem_cons,List.mem_flatMap]
          refine Or.inr ⟨(m,w),hw,?_⟩
          have hh := follow21_mem P m S L ord sub tr
          have app : (P ++ [m]) ++ S = P ++ m :: S := by simp
          have app' : (A ++ [m]) ++ S = A ++ m :: S := by simp
          rw [← app] at tr opt full hi
          rw [← app']
          exact ih _ _ _ _ w (val.2 _ hw) (Nat.le_of_succ_le_succ size)
            (List.pairwise_cons.mp ord).2 hh tr opt full hi

theorem sorted24 (X : List Nat) (ord : RowSorted X) (w : ∀ m ∈ X, pc 8 m = 3) :
    X.Pairwise (· ≤ ·) := by
  induction X with
  | nil => simp
  | cons m X ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (rowSorted_tail ord)
      (fun a ha => w a (List.mem_cons_of_mem m ha))⟩
    intro a ha
    have q := (List.pairwise_cons.mp ord).1 a ha
    rw [rowKey,rowKey,w m List.mem_cons_self,w a (List.mem_cons_of_mem m ha)] at q
    omega

theorem smSub24 (P Q : List Nat) (sub : P.Sublist Q) : sm P up24 ≤ sm Q up24 := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [sm_cons]; omega
  | cons_cons a _ ih => rw [sm_cons,sm_cons]; omega

def sideDomain24 (P Q : List Nat) (ok : Nat → Prop) :=
  ∀ U : List Nat, Triple (P ++ U) → (∀ m ∈ U, m < 256) → (∀ m ∈ U, ok m) → U ⊆ Q

theorem bothSides24 (P X Y Z L R : List Nat) (n : Nat) (t u : Walk24)
    (valX : walkValid24 true n P L t = true)
    (valY : walkValid24 false 5 P R u = true)
    (domX : sideDomain24 P L (fun m => pc 8 m = 3 ∧ m < 128))
    (domY : sideDomain24 P R (fun m => pc 8 m = 3 ∧ 128 ≤ m))
    (length : P.length + n = 14)
    (opt : Optimal (P ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = P ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (hi : sm (P ++ X ++ Y ++ Z) up24 ≤ 1)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ walkOut24 n [] t ∧ Y ∈ walkOut24 5 [] u := by
  obtain ⟨len,ord,bd,cols,_,tr⟩ := from_root _ h
  have px := (List.sublist_append_left (P ++ X) Y).trans (List.sublist_append_left _ Z)
  have py : (P ++ Y).Sublist (P ++ X ++ Y ++ Z) :=
    ((List.sublist_append_left P X).append (List.Sublist.refl Y)).trans (List.sublist_append_left _ Z)
  have sx := (List.sublist_append_right P X).trans px
  have sy := (List.sublist_append_right P Y).trans py
  have xtr : Triple (P ++ X) := fun a b c h => tr a b c (h.trans px)
  have ytr : Triple (P ++ Y) := fun a b c h => tr a b c (h.trans py)
  have wx := sorted24 X (List.Pairwise.sublist sx ord) (fun m hm => (xx m hm).1)
  have wy := sorted24 Y (List.Pairwise.sublist sy ord) (fun m hm => (yy m hm).1)
  have bx := fun m hm => bd m (sx.subset hm)
  have by' := fun m hm => bd m (sy.subset hm)
  have xcap : X.length ≤ n := by simp only [List.length_append] at len; omega
  have ycap : Y.length ≤ 5 := by
    have test : ∀ m : Fin 256, 128 ≤ m.val → m.val.testBit 7 = true := by decide +kernel
    have eq : Y.filter (fun x => x.testBit 7) = Y :=
      List.filter_eq_self.mpr fun m hm => test ⟨m,by' m hm⟩ (yy m hm).2
    rw [← eq]
    exact Nat.le_trans (List.Sublist.length_le (sy.filter _)) (cols 7 (by decide))
  constructor
  · apply walkSound24 true n P [] X (Y ++ Z) L t valX xcap wx (domX X xtr bx xx) xtr
    · intro _
      rw [← List.append_assoc]
      exact opt
    · exact fun j hj => Nat.le_trans (List.Sublist.length_le (px.filter _)) (cols j hj)
    · exact Nat.le_trans (smSub24 _ _ px) hi
  · apply walkSound24 false 5 P [] Y [] R u valY ycap wy (domY Y ytr by' yy) ytr
    · simp
    · exact fun j hj => Nat.le_trans (List.Sublist.length_le (py.filter _)) (cols j hj)
    · exact Nat.le_trans (smSub24 _ _ py) hi
end Phase75
