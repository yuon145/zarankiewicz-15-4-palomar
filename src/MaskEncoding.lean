module
public import Mask
@[expose] public section


/-! Lean 4.36.0. Independent review of the unsorted bit-mask representation
    used in Phase 5, degree8.cpp. The leading list element is bit zero.
    No enumeration, search result, or assumption about a C++ runtime is used. -/
namespace Z15Review71
open Z15 Deletion

def pack (p : I → Bool) : List I → Nat
  | [] => 0
  | j :: js => 2 * pack p js + (if p j then 1 else 0)

/-- Number of set bits among the n least significant bits of m. -/
def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (m % 2) + pc n (m / 2)

theorem pack_bound (p : I → Bool) (L : List I) : pack p L < 2 ^ L.length := by
  induction L with
  | nil => simp [pack]
  | cons j js ih =>
    rw [pack, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem read_bit (p : I → Bool) (L : List I) (k : Nat) :
    (pack p L).testBit k = ((L[k]?).map p).getD false := by
  induction L generalizing k with
  | nil => simp [pack]
  | cons j js ih =>
    cases k with
    | zero =>
      rw [pack, Nat.testBit_zero]
      cases hp : p j <;> simp [hp] <;> omega
    | succ k =>
      rw [pack, Nat.testBit_succ]
      have h : (2 * pack p js + (if p j then 1 else 0)) / 2 = pack p js := by
        split <;> omega
      rw [h, ih]
      simp

theorem pack_or (p q : I → Bool) (L : List I) :
    (pack p L ||| pack q L) = pack (fun j => p j || q j) L := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, read_bit, read_bit, read_bit]
  cases L[k]? <;> rfl

theorem pack_and (p q : I → Bool) (L : List I) :
    (pack p L &&& pack q L) = pack (fun j => p j && q j) L := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, read_bit, read_bit, read_bit]
  cases L[k]? <;> rfl

theorem pack_pc (p : I → Bool) (L : List I) :
    pc L.length (pack p L) = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons j js ih =>
    rw [pack, List.length_cons, pc]
    have h : (2 * pack p js + (if p j then 1 else 0)) / 2 = pack p js := by
      split <;> omega
    rw [h, ih]
    cases hp : p j <;> simp [List.filter,hp] <;> omega

def zeros (M : Mat) (a b : I) := pack (fun j => !(M b j)) (inside M a)
def ones (M : Mat) (a j : I) := pack (fun i => M i j) (allLines.erase a)

theorem zeros_size (M : Mat) (a b : I) (ha : row M allLines a = 8) :
    zeros M a b < 256 := by
  unfold zeros
  have h := pack_bound (fun j => !(M b j)) (inside M a)
  rw [inside_size M a ha] at h
  exact h

theorem ones_size (M : Mat) (a j : I) : ones M a j < 16384 := by
  unfold ones
  have h := pack_bound (fun i => M i j) (allLines.erase a)
  rw [lenErase] at h
  exact h

theorem zeros_weight (M : Mat) (a b : I) (ha : row M allLines a = 8) :
    pc 8 (zeros M a b) = (misses M a b).length := by
  unfold zeros misses
  rw [← inside_size M a ha, pack_pc]

theorem ones_weight (M : Mat) (a j : I) :
    pc 14 (ones M a j) = col M (allLines.erase a) j := by
  unfold ones col
  rw [← lenErase a, pack_pc]
  exact (filter_count (allLines.erase a) (fun i => M i j)).symm

theorem triple_count (M : Mat) (a b x y : I) (ha : row M allLines a = 8) :
    pc 8 (zeros M a b ||| zeros M a x ||| zeros M a y) =
    (missedByAny M a b x y).length := by
  unfold zeros missedByAny
  rw [pack_or, pack_or, ← inside_size M a ha, pack_pc]
  simp only [Bool.not_and]

theorem quad_count (M : Mat) (a j k l t : I) :
    pc 14 (ones M a j &&& ones M a k &&& ones M a l &&& ones M a t) =
    ((allLines.erase a).filter (fun i => M i j && M i k && M i l && M i t)).length := by
  unfold ones
  rw [pack_and, pack_and, pack_and, ← lenErase a, pack_pc]

/-- The inner test is over distinct *row indices*, allowing repeated masks. -/
def Inner (M : Mat) (a : I) : Prop :=
  ∀ b x y : I, [a,b,x,y].Nodup →
    5 ≤ pc 8 (zeros M a b ||| zeros M a x ||| zeros M a y)

/-- The extension test concerns four distinct *column indices* with at least
    one outside the pivot support. Equal column masks are not excluded. -/
def Outer (M : Mat) (a : I) : Prop :=
  ∀ j k l t : I, [j,k,l,t].Nodup → (¬ ∀ c ∈ [j,k,l,t], M a c = true) →
    pc 14 (ones M a j &&& ones M a k &&& ones M a l &&& ones M a t) ≤ 3

theorem inner_of_safe (M : Mat) (a : I) (ha : row M allLines a = 8)
    (safe : NoFour M) : Inner M a := by
  intro b x y nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  rw [triple_count M a b x y ha]
  exact miss_three M safe a ha b x y nd.1.1 (Ne.symm nd.1.2.1) (Ne.symm nd.2.1.1)
    (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) nd.2.2.1

theorem outer_of_safe (M : Mat) (a : I) (safe : NoFour M) : Outer M a := by
  intro j k l t nd _
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  have h := (noFour_iff _).mp (safe_transpose M safe) j k l t nd.1.1
    (Ne.symm nd.1.2.1) (Ne.symm nd.2.1.1) (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) nd.2.2.1
  rw [quad_count]
  apply Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ List.erase_sublist))
  simpa only [tripleCols,common,transpose,List.filter_filter,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm] using h

/-- Four distinct rows always contain three different from the pivot,
    including when the pivot itself does not lie in that set. -/
theorem pick_three (a : I) (R : List I) (nr : R.Nodup) (lr : R.length = 4) :
    ∃ b x y, [a,b,x,y].Nodup ∧ b ∈ R ∧ x ∈ R ∧ y ∈ R := by
  have low : 3 ≤ (R.erase a).length := by
    by_cases ha : a ∈ R
    · rw [List.length_erase_of_mem ha,lr]
      decide
    · rw [List.erase_of_not_mem ha,lr]
      decide
  let T := (R.erase a).take 3
  have nod : (a :: T).Nodup :=
    List.nodup_cons.mpr ⟨fun h => nr.not_mem_erase (List.mem_of_mem_take h),
      (List.take_sublist _ _).nodup (nr.erase a)⟩
  have hlen : (a :: T).length = 4 := by
    unfold T
    rw [List.length_cons,List.length_take,Nat.min_eq_left low]
  obtain ⟨u,b,x,y,e⟩ := fourItems hlen
  have eq := (List.cons.inj e).2
  have sub : [b,x,y] ⊆ R := by
    rw [← eq]
    exact fun _ h => List.mem_of_mem_erase (List.mem_of_mem_take h)
  rw [eq] at nod
  exact ⟨b,x,y,nod,sub (by simp),sub (by simp),sub (by simp)⟩

/-- Exact characterization of the forbidden-rectangle condition at a
    degree-eight pivot. No hypotheses on total weight or the 14x14 bound. -/
theorem mask_iff (M : Mat) (a : I) (ha : row M allLines a = 8) :
    NoFour M ↔ Inner M a ∧ Outer M a := by
  constructor
  · exact fun h => ⟨inner_of_safe M a ha h,outer_of_safe M a h⟩
  rintro ⟨hi,ho⟩
  apply (noFour_iff_rect M).mpr
  rintro ⟨R,C,nr,nc,lr,lc,hits⟩
  by_cases hin : ∀ j ∈ C, M a j = true
  · obtain ⟨b,x,y,nd,hb,hx,hy⟩ := pick_three a R nr lr
    have large := hi b x y nd
    rw [triple_count M a b x y ha] at large
    let p := fun j => M b j && M x j && M y j
    have sub : C ⊆ (inside M a).filter p := by
      intro j hj
      have hj' : j ∈ inside M a := List.mem_filter.mpr ⟨memAll j,hin j hj⟩
      exact List.mem_filter.mpr ⟨hj',by simp only [p,hits b hb j hj,hits x hx j hj,hits y hy j hj,Bool.and_self]⟩
    have cap := partition_len (inside M a) p
    rw [inside_size M a ha] at cap
    have lower := nc.length_le_of_subset sub
    change 5 ≤ ((inside M a).filter (fun j => !(p j))).length at large
    omega
  · obtain ⟨j,k,l,t,rfl⟩ := fourItems lc
    have upper := ho j k l t nc hin
    rw [quad_count] at upper
    have sub : R ⊆ (allLines.erase a).filter (fun i => M i j && M i k && M i l && M i t) := by
      intro i hi'
      have ne : i ≠ a := by
        intro eq
        subst i
        exact hin (hits a hi')
      apply List.mem_filter.mpr
      refine ⟨(List.mem_erase_of_ne ne).mpr (memAll i),?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨hits i hi' j (by simp),hits i hi' k (by simp)⟩,
        hits i hi' l (by simp)⟩,hits i hi' t (by simp)⟩
    have lower := nr.length_le_of_subset sub
    rw [lr] at lower
    exact (by decide : ¬ 4 ≤ 3) (Nat.le_trans lower upper)

/-- A column bit constructed by finish is the complement of the corresponding
    inner zero-mask bit. Both orders are inherited from the same matrix. -/
theorem inside_bit (M : Mat) (a : I) (r c : Nat)
    (hr : r < (allLines.erase a).length) (hc : c < (inside M a).length) :
    (ones M a (inside M a)[c]).testBit r =
      !((zeros M a (allLines.erase a)[r]).testBit c) := by
  unfold ones zeros
  rw [read_bit,read_bit,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hc]
  simp

def missing (M : Mat) (a : I) :=
  total (allLines.erase a) (fun i => pc 8 (zeros M a i))

def external (M : Mat) (a : I) :=
  total (outside M a) (fun j => pc 14 (ones M a j))

theorem mass_balance (M : Mat) (a : I) (ha : row M allLines a = 8) :
    weight M + missing M a = 120 + external M a := by
  have perRow : ∀ i, row M allLines i + pc 8 (zeros M a i) =
      8 + row M (outside M a) i := by
    intro i
    have h := partition_len (inside M a) (M i)
    rw [inside_size M a ha, ← count_bit] at h
    have p := partition_sum allLines (M a) (bit M i)
    change row M (inside M a) i + row M (outside M a) i = row M allLines i at p
    rw [zeros_weight M a i ha]
    unfold misses
    omega
  have s := congr_total (L := allLines.erase a)
    (f := fun i => row M allLines i + pc 8 (zeros M a i))
    (g := fun i => 8 + row M (outside M a) i) (fun i _ => perRow i)
  rw [tot_add,tot_add,tot_const,lenErase,mass M (allLines.erase a) (outside M a)] at s
  have out : external M a = total (outside M a) (col M (allLines.erase a)) :=
    congr_total (fun j _ => ones_weight M a j)
  unfold weight
  rw [peel (memAll a),ha,out]
  unfold missing
  omega

/-- Both directions, including weight, for every 15 by 15 Boolean matrix
    at a pivot of degree eight. No assumption on z(14,14;4,4). -/
theorem core_iff (M : Mat) (a : I) (ha : row M allLines a = 8) :
    Core M ↔ Inner M a ∧ Outer M a ∧ external M a = 26 + missing M a := by
  unfold Core
  rw [mask_iff M a ha]
  have balance := mass_balance M a ha
  constructor
  · rintro ⟨⟨hi,ho⟩,hw⟩
    exact ⟨hi,ho,by omega⟩
  · rintro ⟨hi,ho,eqn⟩
    exact ⟨⟨hi,ho⟩,by omega⟩

theorem small_iff (M : Mat) :
    Small M ↔ ColumnMin9 M ∧ (∀ i, 8 ≤ row M allLines i) ∧
      ∃ a, row M allLines a = 8 ∧ Inner M a ∧ Outer M a ∧
        external M a = 26 + missing M a := by
  constructor
  · rintro ⟨core,cols,rows,a,ha⟩
    exact ⟨cols,rows,a,ha,(core_iff M a ha).mp core⟩
  · rintro ⟨cols,rows,a,ha,h⟩
    exact ⟨(core_iff M a ha).mpr h,cols,rows,a,ha⟩

theorem pack_eq_at {p q : I → Bool} {L : List I} (e : pack p L = pack q L)
    {j : I} (hj : j ∈ L) : p j = q j := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hj
  have h := congrArg (fun m : Nat => m.testBit k) e
  change (pack p L).testBit k = (pack q L).testBit k at h
  rw [read_bit,read_bit,List.getElem?_eq_getElem hk] at h
  exact h

/-- With the pivot label and the support order fixed, the residual row
    masks and the exterior column masks determine every matrix entry. -/
theorem encoding_injective (M N : Mat) (a : I)
    (support : inside M a = inside N a)
    (hin : ∀ i, i ≠ a → zeros M a i = zeros N a i)
    (hout : ∀ j ∈ outside M a, ones M a j = ones N a j) : M = N := by
  funext i j
  have in_M : j ∈ inside M a ↔ M a j = true := by
    simp only [inside,List.mem_filter,memAll,true_and]
  have in_N : j ∈ inside N a ↔ N a j = true := by
    simp only [inside,List.mem_filter,memAll,true_and]
  by_cases rowEq : i = a
  · subst i
    rw [Bool.eq_iff_iff, ← in_M, ← in_N, support]
  by_cases h : j ∈ inside M a
  · have e := hin i rowEq
    unfold zeros at e
    rw [← support] at e
    have neg : (!M i j) = (!N i j) := pack_eq_at e h
    simpa using congrArg Bool.not neg
  · have m : M a j = false := by
      cases u : M a j
      · rfl
      · exact False.elim (h (in_M.mpr u))
    have jOut : j ∈ outside M a := List.mem_filter.mpr ⟨memAll j,by simp [m]⟩
    have iIn : i ∈ allLines.erase a := (List.mem_erase_of_ne rowEq).mpr (memAll i)
    have e := hout j jOut
    unfold ones at e
    exact pack_eq_at e iIn

end Z15Review71
