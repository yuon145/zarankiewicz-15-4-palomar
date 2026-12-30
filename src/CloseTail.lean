module
public import SelectMasks
public import EncodeTail
public import TailSuffices
public import All50
@[expose] public section


/-!
This closes the finite tail for any order of the rows and columns.
The only input not proved here is coverage of the internal search.
-/
namespace CloseTail
open Z15 Deletion TenPivot TenFrontier EncodeTail MasksTail Digits SelectMasks TailSuffices

theorem quad_in {f : I → Nat} {A : List I} (nd : A.Nodup) (t : Nat)
    (ht : t ∈ quads (A.map f)) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ j ∈ A, x ≠ y ∧ x ≠ z ∧ x ≠ j ∧
      y ≠ z ∧ y ≠ j ∧ z ≠ j ∧ t = (f x &&& (f y &&& (f z &&& f j))) := by
  induction A with
  | nil => simp [quads] at ht
  | cons i A ih =>
    obtain ⟨ni,na⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,quads,List.mem_append] at ht
    rcases ht with hit|hit
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
      obtain ⟨y,hy,z,hz,j,hj,yz,yj,zj,rfl⟩ := triple_in na u hu
      exact ⟨i,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,
        j,List.mem_cons_of_mem _ hj,fun e => ni (e.symm ▸ hy),fun e => ni (e.symm ▸ hz),
        fun e => ni (e.symm ▸ hj),yz,yj,zj,rfl⟩
    · obtain ⟨x,hx,y,hy,z,hz,j,hj,xy,xz,xj,yz,yj,zj,eq⟩ := ih na hit
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,
        j,List.mem_cons_of_mem _ hj,xy,xz,xj,yz,yj,zj,eq⟩

theorem short_digits (R : List I) (f : I → Bool) (lr : R.length = 14) :
    addDigits (R.map f) < 16384 := by
  have b := bound (R.map f)
  rw [List.length_map,lr] at b
  exact b

theorem digit_test {R : List I} {a : I} (pr : R.Perm (rest a)) (lr : R.length = 14)
    (f : I → Bool) (h : ((rest a).filter f).length ≤ 3) :
    ok (addDigits (R.map f)) = true := by
  apply beq_iff_eq.mpr
  apply (ClearBits.three _ (short_digits R f lr)).mpr
  rw [pop_map _ _ (Nat.le_of_eq lr),(pr.filter f).length_eq]
  exact h

theorem low_accept {M : Mat} {a : I} {R C : List I} (pr : R.Perm (rest a))
    (pc : C.Perm (inside M a)) (lr : R.length = 14) (lc : C.length = 10)
    (lo : LowTest M a) : accepts 3 (encode M R C) = true := by
  apply accepts_three
  rw [columns_eq M R C lc,mandatory_eq M a R C pr pc lc]
  intro t ht
  have nd : C.Nodup := pc.symm.nodup (List.filter_sublist.nodup nodupAll)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,rfl⟩ := triple_in nd t ht
  have claim := lo.2.2.2 x (pc.mem_iff.mp hx) y (pc.mem_iff.mp hy) z (pc.mem_iff.mp hz) xy xz yz
  unfold support
  rw [and_digits,and_digits,and_digits]
  apply digit_test pr lr
  simpa only [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] using claim

theorem high_accept {M : Mat} {a : I} {R C : List I} (pr : R.Perm (rest a))
    (pc : C.Perm (inside M a)) (lr : R.length = 14) (lc : C.length = 10)
    (k : Nat) (hk : k ≤ 2) (hi : HighTest M a k) :
    accepts k (encode M R C) = true := by
  obtain ⟨X,len,nx,cols,_,safe⟩ := hi
  have nd : C.Nodup := pc.symm.nodup (List.filter_sublist.nodup nodupAll)
  have both : (X ++ C).Nodup := List.nodup_append.mpr ⟨nx,nd,by
    intro j hj x hx eq
    subst x
    exact (cols j hj).1 (pc.mem_iff.mp hx)⟩
  have sub : X ++ C ⊆ inside M a ++ X := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append.mpr (Or.inr hi)
    · exact List.mem_append.mpr (Or.inl (pc.mem_iff.mp hi))
  apply accepts_small _ k hk (X.map (support M R)) (by rw [List.length_map,len])
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    refine ⟨short_digits R _ lr,?_⟩
    unfold support
    rw [pop_map _ _ (Nat.le_of_eq lr),(pr.filter _).length_eq]
    exact (cols j hj).2
  · rw [columns_eq M R C lc,← List.map_append]
    intro t ht
    obtain ⟨x,hx,y,hy,z,hz,j,hj,xy,xz,xj,yz,yj,zj,rfl⟩ := quad_in both t ht
    have claim := safe x (sub hx) y (sub hy) z (sub hz) j (sub hj) xy xz xj yz yj zj
    unfold support
    rw [and_digits,and_digits,and_digits]
    apply digit_test pr lr
    simpa only [Bool.and_assoc] using claim

theorem candidate_passes {M : Mat} {a : I} {k : Nat} (h : Candidate M a k)
    (R C : List I) (pr : R.Perm (rest a)) (pc : C.Perm (inside M a)) :
    accepts k (encode M R C) = true := by
  obtain ⟨cl,rl,_,_,_,hk,_,lowT,highT⟩ := h
  have lr := pr.length_eq.trans rl
  have lc := pc.length_eq.trans cl
  by_cases h3 : k = 3
  · subst k
    exact low_accept pr pc lr lc (lowT rfl)
  · exact high_accept pr pc lr lc k (by omega) (highT (by omega))

/-- No listed array can be the projected block of a candidate, even after
arbitrary row and column permutations. This has no coverage hypothesis. -/
theorem no_listed {M : Mat} {a : I} {k : Nat} (h : Candidate M a k)
    (R C : List I) (pr : R.Perm (rest a)) (pc : C.Perm (inside M a)) :
    (k, encode M R C) ∉ listed := by
  intro mem
  exact Bool.noConfusion ((candidate_passes h R C pr pc).symm.trans (each_false _ _ mem))

/-- Internal hypotheses only. No exterior test and no original NoFour premise.
The remaining proof obligation concerns exhaustiveness of the inner enumeration. -/
def Inner (M : Mat) (a : I) (k : Nat) : Prop :=
  (inside M a).length = 10 ∧ (rest a).length = 14 ∧
  TenLocal.Local M (rest a) (inside M a) ∧
  (∀ x ∈ rest a, row M (inside M a) x ≤ 7) ∧
  4 ≤ ((rest a).filter fun i => row M (inside M a) i == 7).length ∧
  k ≤ 3 ∧ total (rest a) (row M (inside M a)) + k = 90 ∧
  (k = 3 → (TenMark.L M a).length = 3 ∧ (TenMark.U M a).length = 4 ∧
    ∀ j ∈ inside M a, (j ∈ TenMark.L M a → col M (TenMark.U M a) j ≤ 1) ∧
      (j ∉ TenMark.L M a → col M (TenMark.U M a) j = 3))

def Coverage : Prop :=
  ∀ M a k, Inner M a k →
    ∃ R C, R.Perm (rest a) ∧ C.Perm (inside M a) ∧ (k,encode M R C) ∈ listed

theorem inside_only {M : Mat} {a : I} {k : Nat} (h : Candidate M a k) : Inner M a k := by
  obtain ⟨cl,rl,m,w,t,hk,sum,lo,_⟩ := h
  exact ⟨cl,rl,m,w,t,hk,sum,fun eq => ⟨(lo eq).1,(lo eq).2.1,(lo eq).2.2.1⟩⟩

theorem exclude_ten_of_coverage (cover : Coverage) :
    ¬ ∃ M, Regular M 10 10 := by
  rintro ⟨M,h⟩
  obtain ⟨N,a,k,c⟩ := to_candidate h
  obtain ⟨R,C,pr,pc,mem⟩ := cover N a k (inside_only c)
  exact no_listed c R C pr pc mem
end CloseTail
#print axioms CloseTail.no_listed
#print axioms CloseTail.exclude_ten_of_coverage
