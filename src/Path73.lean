module
public import MatrixPath
@[expose] public section


/-! Necessary conditions on a marked path, derived solely from the
recursive search. The statement also covers lists that do not come from
a matrix. Prefix data may include equal masks in distinct positions. -/
namespace Phase73
open Phase72 Z15Review71

theorem path_suffix (zs : List Nat) (n : Nat) (P pool : List Nat) (left : Nat)
    (cols : ∀ k, k < 8 → countCol P k ≤ 5)
    (h : go (fun L => decide (L = zs)) n P pool left = true) :
    ∃ T : List Nat, zs = P ++ T ∧ T.length = n ∧ T ⊆ pool ∧ RowSorted T ∧
      (∀ k, k < 8 → countCol zs k ≤ 5) ∧ cost 8 T ≤ left ∧ Triple T ∧
      ∀ a ∈ P, ∀ b c, [b,c].Sublist T → 5 ≤ pc 8 (a ||| b ||| c) := by
  induction n generalizing P pool left with
  | zero =>
    rw [go,decide_eq_true_eq] at h
    subst zs
    exact ⟨[],(List.append_nil _).symm,rfl,by simp,by simp [RowSorted],cols,
      by simp [cost],by simp [Triple],by simp⟩
  | succ n ih =>
    rw [go,List.any_eq_true] at h
    obtain ⟨m,mem,step⟩ := h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at step
    obtain ⟨⟨⟨pay,good⟩,_⟩,next⟩ := step
    have cols' : ∀ k, k < 8 → countCol (P ++ [m]) k ≤ 5 := by
      intro k hk
      rw [count_update]
      split
      · next hm => have := (bad_ok_iff P m).mp good k hk hm; omega
      · exact cols k hk
    obtain ⟨T,eq,len,sub,s,ct,bud,tr,prev⟩ := ih _ _ _ cols' next
    have keep := fun u (hu : u ∈ T) => (nextRows_mem P pool m n left u).mp (sub hu)
    refine ⟨m::T,by simpa only [List.append_assoc,List.singleton_append] using eq,
      by rw [List.length_cons,len],?_,?_,ct,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | ht
      · exact mem
      · exact (keep u ht).1
    · exact List.pairwise_cons.mpr ⟨fun u hu => (keep u hu).2.1,s⟩
    · rw [Nat.mul_succ] at pay
      rw [cost_cons]; omega
    · intro a b c hs
      rcases List.sublist_cons_iff.mp hs with h' | ⟨_,e,t⟩
      · exact tr a b c h'
      · obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact prev _ (by simp) b c t
    · intro a ha b c hs
      rcases List.sublist_cons_iff.mp hs with h' | ⟨_,e,t⟩
      · exact prev a (List.mem_append_left _ ha) b c h'
      · obtain ⟨rfl,rfl⟩ := List.cons.inj e
        have q := (keep c (List.singleton_sublist.mp t)).2.2.2 a ha
        rw [Nat.or_assoc,Nat.or_comm c,← Nat.or_assoc] at q
        exact q

theorem from_root (zs : List Nat)
    (h : go (fun L => decide (L = zs)) 14 [] rowPool 40 = true) :
    zs.length = 14 ∧ RowSorted zs ∧ (∀ m ∈ zs, m < 256) ∧
    (∀ k, k < 8 → countCol zs k ≤ 5) ∧ cost 8 zs ≤ 40 ∧ Triple zs := by
  obtain ⟨T,eq,len,sub,s,ct,bud,tr,_⟩ :=
    path_suffix zs 14 [] rowPool 40 (by simp [countCol]) h
  rw [List.nil_append] at eq
  subst T
  exact ⟨len,s,fun m hm => ((mem_rowPool m).mp (sub hm)).1,ct,bud,tr⟩

end Phase73
