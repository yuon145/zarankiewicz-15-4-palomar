module
public import Canonical
public import Go
public import Extend
public import DoubleMiss
@[expose] public section


/-! Connect actual matrices to the two list traversals. A repeated mask
still occupies a separate position in a sublist. -/
namespace Phase72
open Z15 Deletion Z15Review71

def readColumn (k : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => 2 * readColumn k ms + (if m.testBit k then 0 else 1)

def front (U : List Nat) := (List.range 8).map (fun k => readColumn k U)

theorem readColumn_pack (M : Mat) (k : Nat) (hk : k < (inside M 0).length) (R : List I) :
    readColumn k (R.map (zeros M 0)) = pack (fun i => M i (inside M 0)[k]) R := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    rw [List.map_cons, readColumn, ih, pack]
    have e : (zeros M 0 i).testBit k = !(M i (inside M 0)[k]) := by
      rw [zeros,read_bit,List.getElem?_eq_getElem hk]
      rfl
    rw [e]
    cases M i (inside M 0)[k] <;> rfl

theorem front_correct (M : Mat) (ha : row M allLines 0 = 8) :
    front (Z M) = (inside M 0).map (ones M 0) := by
  unfold front
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,List.length_map,inside_size M 0 ha]
  · intro k _ hk
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    exact readColumn_pack M k (by simpa only [List.length_map] using hk) _

theorem matrix_triples (M : Mat) (ha : row M allLines 0 = 8)
    (safe : NoFour M) : Triple (Z M) := by
  intro a b c h
  obtain ⟨L,sl,eq⟩ := List.sublist_map_iff.mp h
  have len : ((0:I) :: L).length = 4 := by
    have e := congrArg List.length eq
    simp only [List.length_cons,List.length_nil,List.length_map] at e ⊢
    omega
  obtain ⟨z,i,j,k,t⟩ := fourItems len
  obtain ⟨rfl,rfl⟩ := List.cons.inj t
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  obtain ⟨rfl,rfl,rfl,_⟩ := eq
  have nd : ((0:I) :: (allLines.erase 0)).Nodup := nodupAll
  exact ((mask_iff M 0 ha).mp safe).1 i j k ((sl.cons_cons 0).nodup nd)

theorem matrix_four_cols (M : Mat) (safe : NoFour M) (j k l t : I)
    (nd : [j,k,l,t].Nodup) :
    pc 14 (ones M 0 j &&& ones M 0 k &&& ones M 0 l &&& ones M 0 t) ≤ 3 := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    not_or,List.nodup_nil,and_true] at nd
  have h := (noFour_iff _).mp (safe_transpose M safe) j k l t nd.1.1
    (Ne.symm nd.1.2.1) (Ne.symm nd.2.1.1) (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) nd.2.2.1
  rw [quad_count]
  apply Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ List.erase_sublist))
  simpa only [tripleCols,common,transpose,List.filter_filter,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm] using h

theorem matrix_quads (M : Mat) (ha : row M allLines 0 = 8)
    (safe : NoFour M) : Quad (front (Z M) ++ O M) := by
  intro a b c d h
  unfold O at h
  rw [front_correct M ha,← List.map_append] at h
  obtain ⟨L,sl,eq⟩ := List.sublist_map_iff.mp h
  have len : L.length = 4 := by
    have e := congrArg List.length eq
    simp only [List.length_cons,List.length_nil,List.length_map] at e
    omega
  obtain ⟨i,j,k,l,rfl⟩ := fourItems len
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
  exact matrix_four_cols M safe i j k l
    (sl.nodup ((List.filter_append_perm (M 0) allLines).symm.nodup nodupAll))

theorem costZ (M : Mat) : cost 8 (Z M) = missing M 0 := by
  unfold cost Z missing total
  rw [List.map_map]
  rfl

theorem costO (M : Mat) : cost 14 (O M) = external M 0 := by
  unfold cost O external total
  rw [List.map_map]
  rfl

/-- No degree-eight input can trigger the E>5 defensive abort. -/
theorem abort_unreachable (M : Mat) (ha : row M allLines 0 = 8) (safe : NoFour M) :
    ((Z M).filter (fun m => decide (pc 8 m = 2))).length ≤ 5 :=
  double_miss_le_five _ (matrix_triples M ha safe)

theorem outer_target (M : Mat) (ha : row M allLines 0 = 8)
    (hw : weight M = 146) : cost 14 (O M) = 26 + cost 8 (Z M) := by
  rw [costO,costZ]
  have := mass_balance M 0 ha
  omega

theorem inner_limits (M : Mat) (safe : NoFour M) (hw : weight M = 146)
    (hd : DeletedBound129 M) (ha : row M allLines 0 = 8) :
    (∀ m ∈ Z M, m < 256) ∧ (∀ m ∈ Z M, 2 ≤ pc 8 m) ∧
    (∀ k, k < 8 → countCol (Z M) k ≤ 5) ∧ cost 8 (Z M) ≤ 40 := by
  obtain ⟨_,_,cols,_,_,_⟩ := mask_budget M hw hd 0 ha
  refine ⟨?_,?_,counts_from_deficit M 0 ha cols,?_⟩
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact zeros_size M 0 i ha
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have ne := (nodupAll.mem_erase_iff.mp hi).1
    rw [zeros_weight M 0 i ha]
    exact miss_min M safe hw hd 0 ha i (Ne.symm ne)
  · obtain ⟨_,_,_,cap,_,_⟩ := mask_budget M hw hd 0 ha
    have eq : missing M 0 = total (inside M 0) (deficit M 0) := by
      let f := fun i j => if M i j then 0 else 1
      have r : ∀ i, pc 8 (zeros M 0 i) = total (inside M 0) (f i) := by
        intro i
        rw [zeros_weight M 0 i ha, misses, ← Deletion.filter_count]
        apply congr_total
        intro j _
        cases e : M i j <;> simp [f,e]
      have s : ∀ j, deficit M 0 j = total (allLines.erase 0) (fun i => f i j) := by
        intro j
        rw [deficit,← Deletion.filter_count]
        apply congr_total
        intro i _
        cases e : M i j <;> simp [f,e]
      unfold missing
      simp only [r]
      rw [show deficit M 0 = (fun j => total (allLines.erase 0) (fun i => f i j)) from funext s]
      exact exchange _ _ f
    rw [costZ,eq]
    exact cap

theorem outer_limits (M : Mat) (hw : weight M = 146) (hd : DeletedBound129 M)
    (ha : row M allLines 0 = 8) :
    (O M).length = 7 ∧ (∀ m ∈ O M, m < 16384) ∧ (∀ m ∈ O M, 9 ≤ pc 14 m) := by
  obtain ⟨_,sz,_,_,lo,_⟩ := mask_budget M hw hd 0 ha
  refine ⟨by rw [O,List.length_map,sz],?_,?_⟩
  · intro m hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact ones_size M 0 j
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    rw [ones_weight]
    exact lo j hj

end Phase72
