module
public import NineInside
@[expose] public section


/-!
Canonical representation in 11 columns, adapted from the submitted
Phase 8B Remask8, Order8, Canon8 and Prune8 modules. Only the matrix,
digit encoding and the new 11-column bridge are imported here.

The key prefers fewer zero entries and, at equal weight, larger masks.
Only strict improvements suffice to discard an initial segment.
-/
namespace Nine

def remask (Q : List Nat) (m : Nat) := MasksTail.addDigits (Q.map m.testBit)

open Z15 EncodeTail Digits MasksTail

theorem remask_id (m : Nat) (hm : m < 2048) :
    remask (List.range 11) m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold remask
  by_cases hi : i < 11
  · rw [get_digit _ _ (by simpa),List.getElem_map,List.getElem_range]
  · have hl : 2^11 ≤ (2^i : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Digits.bound ((List.range 11).map m.testBit)
    rw [List.length_map,List.length_range] at hh
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh hl)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hl)).symm

theorem pc_remask (Q : List Nat) (m : Nat) (hq : Q.Perm (List.range 11)) (hm : m < 2048) :
    pc (remask Q m) = pc m := by
  suffices pc (remask Q m) = pc (remask (List.range 11) m) by
    exact this.trans (congrArg pc (remask_id m hm))
  have len : Q.length = 11 := hq.length_eq.trans (List.length_range)
  rw [pc,remask,pc,remask,pop_map _ _ (by omega),pop_map _ _ (by simp)]
  exact (hq.filter _).length_eq

theorem remask_encode (M : Mat) (R C : List I) (Q : List Nat)
    (lc : C.length = 11) (hq : Q.Perm (List.range 11)) :
    ∃ D, D.Perm C ∧ encode M R D = (encode M R C).map (remask Q) := by
  let atC := fun i : Nat => C[i]?.getD (0:I)
  have pos (i : Nat) (hi : i < C.length) : atC i = C[i] := by
    simp [atC,List.getElem?_eq_getElem hi]
  have orig : (List.range 11).map atC = C := by
    apply List.ext_getElem
    · simp [lc]
    · intro i hi h
      rw [List.getElem_map,List.getElem_range,pos i h]
  refine ⟨Q.map atC,orig ▸ hq.map atC,?_⟩
  rw [encode, encode, List.map_map]
  apply List.map_congr_left
  intro x _
  change addDigits ((Q.map atC).map fun j => !(M x j)) = remask Q _
  rw [List.map_map,remask]
  apply congrArg addDigits
  apply List.map_congr_left
  intro j hj
  have lt : j < C.length := by rw [lc];exact List.mem_range.mp (hq.mem_iff.mp hj)
  change (!(M x (atC j))) = (addDigits (C.map fun j => !(M x j))).testBit j
  rw [pos j lt,get_digit _ j (by simpa),List.getElem_map]

def rowKey (m : Nat) := pc m * 2048 + (2047 - m)
def smaller : List Nat → List Nat → Bool
  | x::X, y::Y =>
      if rowKey x = rowKey y then smaller X Y else decide (rowKey x < rowKey y)
  | _, _ => false

def Sorted (W : List Nat) : Prop := W.Pairwise fun a b => rowKey a ≤ rowKey b

def Optimal (W : List Nat) : Prop :=
  ∀ U Q : List Nat, U.Perm W → Q.Perm (List.range 11) →
    smaller (U.map (remask Q)) W = false

theorem smaller_append {A B : List Nat} (X Y : List Nat)
    (h : smaller A B = true) : smaller (A ++ X) (B ++ Y) = true := by
  induction A generalizing B with
  | nil => simp [smaller] at h
  | cons x A ih =>
    cases B with
    | nil => simp [smaller] at h
    | cons y B =>
      by_cases e : rowKey x = rowKey y
      · simp only [smaller, e, ↓reduceIte, List.cons_append] at h ⊢
        exact ih h
      · simpa only [smaller,e,↓reduceIte,List.cons_append] using h

theorem Optimal.sub {W U V Q : List Nat} (h : Optimal W) (su : U.Sublist W)
    (pv : V.Perm U) (pq : Q.Perm (List.range 11)) :
    smaller (V.map (remask Q)) W = false := by
  obtain ⟨T,pt⟩ := su.exists_perm_append
  have r := h _ _ ((pv.append_right T).trans pt.symm) pq
  rw [List.map_append] at r
  apply Bool.eq_false_iff.mpr
  intro bad
  have hit := smaller_append (T.map (remask Q)) [] bad
  rw [List.append_nil, r] at hit
  contradiction

theorem Optimal.prefix {P T : List Nat} (h : Optimal (P++T)) : Optimal P := by
  intro V Q pv pq
  have r := h _ _ (pv.append_right T) pq
  rw [List.map_append] at r
  apply Bool.eq_false_iff.mpr
  intro bad
  exact Bool.noConfusion (r.symm.trans (smaller_append _ _ bad))

theorem Optimal.initial {W P T Q V : List Nat} (h : Optimal W) (eq : W = P++T)
    (pv : V.Perm P) (pq : Q.Perm (List.range 11)) :
    smaller (V.map (remask Q)) P = false := by
  subst W
  exact h.prefix V Q pv pq

theorem rowKey_mono {x y : Nat} (h : rowKey x ≤ rowKey y) : pc x ≤ pc y := by
  unfold rowKey at h
  omega


theorem key_min (F : Nat → Prop) (inh : ∃ x, F x) :
    ∃ x, F x ∧ ∀ y, F y → x ≤ y := by
  obtain ⟨x,hx⟩ := inh
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ y, y < x ∧ F y
    · obtain ⟨y,hy,hf⟩ := h
      exact ih y hy hf
    · exact ⟨x,hx,fun y hy => Nat.le_of_not_gt (fun lt => h ⟨y,lt,hy⟩)⟩

theorem choose_list_min (n : Nat) (F : List Nat → Prop) (inh : ∃ xs, F xs ∧ xs.length = n) :
    ∃ xs, F xs ∧ xs.length = n ∧ ∀ ys, F ys → ys.length = n → smaller ys xs = false := by
  induction n generalizing F with
  | zero =>
    obtain ⟨xs,hf,hl⟩ := inh
    refine ⟨xs,hf,hl,?_⟩
    intro ys _ ly
    rw [List.length_eq_zero_iff.mp ly]
    rfl
  | succ n ih =>
    let G := fun k : Nat => ∃ x X, rowKey x = k ∧ F (x::X) ∧ X.length = n
    have hit : ∃ k, G k := by
      obtain ⟨(_|⟨x,X⟩),hf,hl⟩ := inh
      · simp at hl
      · exact ⟨rowKey x,x,X,rfl,hf,Nat.succ.inj hl⟩
    obtain ⟨k,⟨x,X,e,hf,hl⟩,hk⟩ := key_min G hit
    obtain ⟨A,⟨a,ea,fa⟩,la,ha⟩ := ih (fun A => ∃ a, rowKey a = k ∧ F (a::A))
      ⟨X,⟨x,e,hf⟩,hl⟩
    refine ⟨a::A,fa,congrArg Nat.succ la,?_⟩
    intro ys hy ly
    cases ys with
    | nil => simp at ly
    | cons b B =>
      have lb := Nat.succ.inj ly
      have le := hk (rowKey b) ⟨b,B,rfl,hy,lb⟩
      rw [smaller,ea]
      split
      · exact ha B ⟨b,by assumption,hy⟩ lb
      · exact decide_eq_false (Nat.not_lt.mpr le)

/-- Lift a permutation of a mapped list to a permutation of its positions.
One occurrence is removed at a time, even if several inputs share an image. -/
theorem perm_map_back {α β : Type} [DecidableEq α] (f : α → β)
    {L : List α} {V : List β} (h : V.Perm (L.map f)) :
    ∃ U : List α, U.Perm L ∧ U.map f = V := by
  induction V generalizing L with
  | nil =>
    have z : L = [] := List.length_eq_zero_iff.mp (by simpa using h.length_eq.symm)
    subst L
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons a V ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    have p := List.perm_cons_erase hx
    obtain ⟨U,u,e⟩ := ih (h.trans (p.map f)).cons_inv
    exact ⟨x::U,(u.cons x).trans p.symm,by rw [List.map_cons,e]⟩

theorem rotate_encode (M : Mat) (R C : List I) (V Q : List Nat)
    (lc : C.length = 11) (pv : V.Perm (encode M R C)) (pq : Q.Perm (List.range 11)) :
    ∃ R' C', R'.Perm R ∧ C'.Perm C ∧ encode M R' C' = V.map (remask Q) := by
  unfold encode at pv
  obtain ⟨R',pr,e⟩ := perm_map_back _ pv
  obtain ⟨C',pc',eq⟩ := remask_encode M R' C Q lc pq
  refine ⟨R',C',pr,pc',?_⟩
  rw [eq,encode,e]

theorem rotate_listed (M : Mat) (R C : List I) (listed : List (List Nat)) (V Q : List Nat)
    (lc : C.length = 11) (pv : V.Perm (encode M R C)) (pq : Q.Perm (List.range 11))
    (mem : V.map (remask Q) ∈ listed) :
    ∃ R' C', R'.Perm R ∧ C'.Perm C ∧ encode M R' C' ∈ listed := by
  obtain ⟨R',C',pr,pcol,e⟩ := rotate_encode M R C V Q lc pv pq
  exact ⟨R',C',pr,pcol,by rw [e]; exact mem⟩

theorem sorted_min {W : List Nat}
    (mn : ∀ V : List Nat, V.Perm W → smaller V W = false) : Sorted W := by
  induction W with
  | nil => exact List.Pairwise.nil
  | cons x W ih =>
    constructor
    · intro y hy
      obtain ⟨L,T,e⟩ := List.append_of_mem hy
      subst W
      have p : (y::x::(L++T)).Perm (x::(L++y::T)) :=
        (List.Perm.swap x y _).trans (List.perm_middle.symm.cons x)
      have d := mn _ p
      apply Nat.le_of_not_gt
      intro lt
      simp only [smaller,Nat.ne_of_lt lt,↓reduceIte,decide_eq_true lt] at d
      contradiction
    · apply ih
      intro V pv
      have d := mn _ (pv.cons x)
      simpa only [smaller,↓reduceIte] using d

theorem Optimal.sorted {W : List Nat} (o : Optimal W) (bd : ∀ m ∈ W, m < 2048) :
    Sorted W := by
  apply sorted_min
  intro V pv
  have h := o _ _ pv (List.Perm.refl _)
  have e : V.map (remask (List.range 11)) = V := by
    refine Eq.trans (b := V.map id) (List.map_congr_left ?_) (List.map_id V)
    intro x hx
    exact remask_id x (bd _ (pv.mem_iff.mp hx))
  rw [e] at h
  exact h

theorem choose_optimal (M : Mat) (a : I) (h : PivotBlock M a) :
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧
      Optimal (encode M R C) ∧ Sorted (encode M R C) := by
  let F := fun W : List Nat =>
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧ encode M R C = W
  have step : ∃ W, F W ∧ W.length = 14 :=
    ⟨_,⟨_,_,List.Perm.refl _,List.Perm.refl _,rfl⟩, by rw [encode,List.length_map,h.lenR]⟩
  obtain ⟨W,⟨R,C,pr,pcol,rfl⟩,lw,mn⟩ := choose_list_min 14 F step
  have lc := pcol.length_eq.trans h.lenI
  have o : Optimal (encode M R C) := by
    intro V Q pv pq
    obtain ⟨R',C',pr',pc',e⟩ := rotate_encode M R C V Q lc pv pq
    exact mn _ ⟨R',C',pr'.trans pr,pc'.trans pcol,e⟩ (by rw [List.length_map,pv.length_eq,lw])
  refine ⟨R,C,pr,pcol,o,o.sorted ?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have b := Digits.bound (C.map (fun j => !(M i j)))
  rw [List.length_map,lc] at b
  exact b

def improve9 (Q : List Nat) : List Nat → List Nat → Bool
  | x::X, y::Y =>
    let z := remask Q y
    if z = x then improve9 Q X Y else decide (x < z ∧ pc y ≤ pc x)
  | _, _ => false

def shrink9 (W V Q : List Nat) : Bool :=
  decide (V.Perm W) && decide (Q.Perm (List.range 11)) && improve9 Q W V

theorem improve9_sound {Q W V : List Nat} (hq : Q.Perm (List.range 11))
    (bw : ∀ m ∈ W, m < 2048) (bv : ∀ m ∈ V, m < 2048)
    (e : improve9 Q W V = true) : smaller (V.map (remask Q)) W = true := by
  induction W generalizing V with
  | nil => simp [improve9] at e
  | cons x X ih =>
    cases V with
    | nil => simp [improve9] at e
    | cons y Y =>
      by_cases hit : remask Q y = x
      · simp only [improve9,hit,↓reduceIte] at e
        rw [List.map_cons,smaller,hit,ite_eq_left rfl]
        exact ih (fun m hm => bw m (List.mem_cons_of_mem _ hm))
                 (fun m hm => bv m (List.mem_cons_of_mem _ hm)) e
      · simp only [improve9,hit,↓reduceIte,decide_eq_true_eq] at e
        have eq := pc_remask Q y hq (bv y List.mem_cons_self)
        have bz : remask Q y < 2048 := by
          have h := Digits.bound (Q.map y.testBit)
          rw [List.length_map,hq.length_eq,List.length_range] at h
          exact h
        have lt : rowKey (remask Q y) < rowKey x := by unfold rowKey; omega
        rw [List.map_cons,smaller,ite_eq_right (Nat.ne_of_lt lt),decide_eq_true_eq]
        exact lt

theorem shrink9_no {W V Q : List Nat} (o : Optimal W)
    (bd : ∀ m ∈ W, m < 2048) (e : shrink9 W V Q = true) : False := by
  simp only [shrink9,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨pv,pq⟩,hit⟩ := e
  have imp := improve9_sound pq bd (fun m hm => bd m (pv.mem_iff.mp hm)) hit
  exact Bool.noConfusion ((o V Q pv pq).symm.trans imp)


theorem choose_valid (M : Mat) (a : I) (h : PivotBlock M a) :
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧
      Valid (encode M R C) ∧ Optimal (encode M R C) ∧ Sorted (encode M R C) := by
  obtain ⟨R,C,pr,pq,o,sorted⟩ := choose_optimal M a h
  exact ⟨R,C,pr,pq,valid_of_block h R C pr pq,o,sorted⟩

end Nine
#print axioms Nine.rotate_listed
#print axioms Nine.choose_valid
#print axioms Nine.shrink9_no
