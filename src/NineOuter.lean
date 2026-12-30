module
public import NineBlock
public import NineWeights
public import CloseTail
@[expose] public section


/-!
An eleven-column projection of a genuine counterexample has four columns
outside it. Order those four original column indices by their degrees before
encoding them, so that their supports give an ordered witness for every
required combination of four columns. Repetitions of a degree are allowed.
-/
namespace Nine
open Z15 Deletion Digits EncodeTail TailSuffices

def columns (D : List Nat) :=
  (List.range 11).map (fun j => MasksTail.addDigits (D.map fun x => !x.testBit j))

theorem cols_encode (M : Mat) (R C : List I) (hc : C.length = 11) :
    columns (encode M R C) = C.map (support M R) := by
  unfold columns encode support
  apply List.ext_getElem
  · simp [hc]
  · intro j hj hk
    have lt : j < C.length := by simpa only [List.length_map] using hk
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.map_map]
    apply congrArg MasksTail.addDigits
    apply List.map_congr_left
    intro i _
    change (!(MasksTail.addDigits (C.map (fun t => !(M i t)))).testBit j) = M i C[j]
    rw [get_digit _ j (by simpa only [List.length_map] using lt),
      List.getElem_map,Bool.not_not]

def ExactDemand (T : Nat) (W : List Nat) : Prop :=
  (T = 94 ∧ (W = [11,11,10,9] ∨ W = [11,10,10,10])) ∨
  (T = 95 ∧ (W = [11,11,9,9] ∨ W = [11,10,10,9] ∨ W = [10,10,10,10]))

theorem ExactDemand.demand {T : Nat} {W : List Nat} (d : ExactDemand T W) :
    Demand T W := by
  rcases d with ⟨e,rfl|rfl⟩|⟨e,rfl|rfl|rfl⟩
  · exact .inl ⟨e,.inl (.refl _)⟩
  · exact .inl ⟨e,.inr (.refl _)⟩
  · exact .inr ⟨e,.inl (.refl _)⟩
  · exact .inr ⟨e,.inr (.inl (.refl _))⟩
  · exact .inr ⟨e,.inr (.inr (.refl _))⟩

theorem Demand.exact {T : Nat} {W : List Nat} (d : Demand T W) :
    ∃ V : List Nat, W.Perm V ∧ ExactDemand T V := by
  rcases d with ⟨e,p|p⟩|⟨e,p|p|p⟩
  · exact ⟨_,p,.inl ⟨e,.inl rfl⟩⟩
  · exact ⟨_,p,.inl ⟨e,.inr rfl⟩⟩
  · exact ⟨_,p,.inr ⟨e,.inl rfl⟩⟩
  · exact ⟨_,p,.inr ⟨e,.inr (.inl rfl)⟩⟩
  · exact ⟨_,p,.inr ⟨e,.inr (.inr rfl)⟩⟩

/-- Lift a prescribed degree order to a permutation of the actual indices. -/
theorem lift_degrees {L : List I} {W : List Nat} (f : I → Nat)
    (h : (L.map f).Perm W) : ∃ X : List I, X.Perm L ∧ X.map f = W := by
  induction W generalizing L with
  | nil =>
    have le := h.length_eq
    have z : L = [] := List.eq_nil_of_length_eq_zero (by simpa using le)
    exact ⟨L,.refl _,by rw [z];rfl⟩
  | cons v vs ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    have p := List.perm_cons_erase ha
    have pm := (p.map f).symm.trans h
    rw [List.map_cons] at pm
    obtain ⟨Y,py,eq⟩ := ih pm.cons_inv
    exact ⟨a::Y,(py.cons a).trans p.symm,by rw [List.map_cons,eq]⟩

/-- Arbitrary partitions and reorderings of the original column indices
are safe, including every quartet of their 14-bit column masks. -/
theorem safe_masks {M : Mat} {a : I} (reg : Regular M 11 11)
    (R C E : List I) (pr : R.Perm (rest a)) (pq : C.Perm (inside M a))
    (pe : E.Perm (outside M a)) :
    Good ((E ++ C).map (support M R)) := by
  have ne : E.Nodup := pe.symm.nodup (List.filter_sublist.nodup nodupAll)
  have nc : C.Nodup := pq.symm.nodup (List.filter_sublist.nodup nodupAll)
  have both : (E ++ C).Nodup := List.nodup_append.mpr ⟨ne,nc,by
    intro i hi j hj eq
    subst j
    have z := (mem_out M a i).mp (pe.mem_iff.mp hi)
    have m := (List.mem_filter.mp (pq.mem_iff.mp hj)).2
    exact Bool.noConfusion (z.symm.trans m)⟩
  have lr : R.length = 14 := pr.length_eq.trans
    (by rw [rest,List.length_erase_of_mem (memAll a),allLines,List.length_finRange])
  intro t ht
  obtain ⟨x,_,y,_,z,_,j,_,xy,xz,xj,yz,yj,zj,rfl⟩ := CloseTail.quad_in both t ht
  have claim := TenOutside.four_rest reg.1.1 a x y z j xy xz xj yz yj zj
  unfold support
  rw [and_digits,and_digits,and_digits]
  apply CloseTail.digit_test (a := a) pr lr
  simpa only [Bool.and_assoc] using claim

theorem outer_exact {M : Mat} {a : I} (reg : Regular M 11 11) (h : PivotBlock M a)
    (R C : List I) (pr : R.Perm (rest a)) (pq : C.Perm (inside M a))
    (hi : total (rest a) (row M (inside M a)) ≤ 95) :
    ∃ X : List Nat, (∀ x ∈ X, x < 16384) ∧
      ExactDemand (total (rest a) (row M (inside M a))) (X.map ClearBits.pop) ∧
      Good (X ++ columns (encode M R C)) := by
  have need := demand _ ((outside M a).map (col M allLines))
    (by rw [List.length_map]; exact out_four M a h.high) (by
      intro d hd
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨reg.2.1.2 j,reg.2.2.2.2 j⟩) h.balance h.heavy hi
  obtain ⟨W,perm,precise⟩ := need.exact
  obtain ⟨E,pe,ew⟩ := lift_degrees _ perm
  have lr := pr.length_eq.trans h.lenR
  refine ⟨E.map (support M R),?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact CloseTail.short_digits R _ lr
  · rw [←ew] at precise
    rw [List.map_map]
    have eq : E.map (ClearBits.pop ∘ support M R) = E.map (col M allLines) := by
      apply List.map_congr_left
      intro j hj
      have out := (mem_out M a j).mp (pe.mem_iff.mp hj)
      have s : col M allLines j = bit M a j + col M (rest a) j := peel (memAll a) _
      rw [show bit M a j = 0 from by simp [bit,out],Nat.zero_add] at s
      exact (support_pop M a R pr j).trans s.symm
    rw [eq]
    exact precise
  · rw [cols_encode M R C (pq.length_eq.trans h.lenI),←List.map_append]
    exact safe_masks reg R C E pr pq pe

theorem outer_of_block {M : Mat} {a : I} (reg : Regular M 11 11) (h : PivotBlock M a)
    (R C : List I) (pr : R.Perm (rest a)) (pq : C.Perm (inside M a))
    (hi : total (rest a) (row M (inside M a)) ≤ 95) :
    ∃ X : List Nat, (∀ x ∈ X, x < 16384) ∧
      Demand (total (rest a) (row M (inside M a))) (X.map ClearBits.pop) ∧
      Good (X ++ columns (encode M R C)) := by
  obtain ⟨X,cap,d,g⟩ := outer_exact reg h R C pr pq hi
  exact ⟨X,cap,d.demand,g⟩

end Nine
#print axioms Nine.outer_exact
#print axioms Nine.outer_of_block
