module
public import Order8
public import Remask8
@[expose] public section


/-!
The choice of a least encoding is over actual orderings of the matrix,
not a quotient by a guessed list of representative masks.
-/
namespace EightB
open Z15 TenPivot EncodeTail CloseTail MasksTail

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
    (lc : C.length = 10) (pv : V.Perm (encode M R C)) (pq : Q.Perm (List.range 10)) :
    ∃ R' C', R'.Perm R ∧ C'.Perm C ∧ encode M R' C' = V.map (remask Q) := by
  unfold encode at pv
  obtain ⟨R',pr,e⟩ := perm_map_back _ pv
  obtain ⟨C',pc',eq⟩ := remask_encode M R' C Q lc pq
  refine ⟨R',C',pr,pc',?_⟩
  rw [eq,encode,e]

theorem rotate_listed (M : Mat) (R C : List I) (k : Nat) (V Q : List Nat)
    (lc : C.length = 10) (pv : V.Perm (encode M R C)) (pq : Q.Perm (List.range 10))
    (mem : (k,V.map (remask Q)) ∈ listed) :
    ∃ R' C', R'.Perm R ∧ C'.Perm C ∧ (k,encode M R' C') ∈ listed := by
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

theorem Optimal.sorted {W : List Nat} (o : Optimal W) (bd : ∀ m ∈ W, m < 1024) :
    Sorted W := by
  apply sorted_min
  intro V pv
  have h := o _ _ pv (List.Perm.refl _)
  have e : V.map (remask (List.range 10)) = V := by
    refine Eq.trans (b := V.map id) (List.map_congr_left ?_) (List.map_id V)
    intro x hx
    exact remask_id x (bd _ (pv.mem_iff.mp hx))
  rw [e] at h
  exact h

theorem choose_optimal (M : Mat) (a : I) (k : Nat) (h : Inner M a k) :
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧
      Optimal (encode M R C) ∧ Sorted (encode M R C) := by
  let F := fun W : List Nat =>
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧ encode M R C = W
  have step : ∃ W, F W ∧ W.length = 14 :=
    ⟨_,⟨_,_,List.Perm.refl _,List.Perm.refl _,rfl⟩, by rw [encode,List.length_map,h.2.1]⟩
  obtain ⟨W,⟨R,C,pr,pcol,rfl⟩,lw,mn⟩ := choose_list_min 14 F step
  have lc := pcol.length_eq.trans h.1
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

end EightB
#print axioms EightB.choose_optimal
#print axioms EightB.rotate_listed
