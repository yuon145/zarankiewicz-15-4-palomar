module
public import GraphDefs8
public import Colors8
@[expose] public section


/-!
The certificate supplies only choices. A proposed omission needs either a
smaller permutation, a cover by too few colors, or a matching subproblem.
The list of terminal prefixes and that of subproblems are both computed.
-/
namespace EightB

private theorem limit_mem {W : List Nat} {D x y : Nat} (a : D.testBit y = true)
    (hx : x < 1024) (hy : y < 1024) (bw : ∀ w ∈ W, w < 1024)
    (h : ∀ w ∈ W, 7 ≤ pc (w ||| x ||| y)) :
    (limit8 W x D).testBit y = true := by
  induction W generalizing D with
  | nil => exact a
  | cons w W ih =>
    rw [limit8]
    apply ih _ (fun z hz => bw z (.tail _ hz)) (fun z hz => h z (.tail _ hz))
    rw [Nat.testBit_and,a,Bool.true_and]
    exact (ok7_iff _ _ (or_lt8 (bw w List.mem_cons_self) hx) hy).mpr (h w List.mem_cons_self)

private theorem saved_smaller {x m D : Nat} (h : D.testBit x = true) (lt : x < m) :
    (D &&& (2^m-1)).testBit x = true := by
  rw [Nat.testBit_and,h,Nat.testBit_two_pow_sub_one,decide_eq_true lt]; rfl

private theorem rest_mem {W X Z : List Nat} {k x D need : Nat} {colors : List (Nat × Nat)}
    (v : Valid (W++(x::X)++Z) k) (n : need ≤ (x::X).length)
    (h : ∀ m ∈ x::X, D.testBit m = true)
    (le : ∀ m ∈ X, m < x)
    (picks : List Nat) (good : restTest8 W need colors D picks = true) :
    x ∈ picks := by
  induction picks generalizing D with
  | nil =>
    simp only [restTest8,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    rcases good with rfl | ⟨lt,a⟩
    · simpa using h x List.mem_cons_self
    · have cap := colors8_bound v h a
      omega
  | cons m ms ih =>
    simp only [restTest8,Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨cut,ok⟩ := good
    by_cases eq : x = m
    · exact List.mem_cons.mpr (.inl eq)
    have hit : (D &&& (2^(m+1)-1)).testBit x = true := by
      rw [cut]; exact h x List.mem_cons_self
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hit
    apply List.mem_cons_of_mem
    apply ih _ ok
    intro y hy
    apply saved_smaller (h y hy)
    rcases List.mem_cons.mp hy with rfl|mem
    · omega
    · have := le y mem; omega

private theorem strict8 {W X Z : List Nat} {x k : Nat}
    (v : Valid (W++(x::X)++Z) k) (s : Sorted (W++(x::X)++Z))
    (hx : ∀ m ∈ x::X, pc m = 4) : ∀ y ∈ X, y < x := by
  intro y hy
  have sub : [x,y].Sublist (W++(x::X)++Z) :=
    (((List.singleton_sublist.mpr hy).cons_cons x).trans (List.sublist_append_right W _)).trans
      (List.sublist_append_left _ _)
  have h := List.pairwise_iff_forall_sublist.mp s sub
  unfold rowKey at h
  rw [hx x List.mem_cons_self,hx y (List.mem_cons_of_mem x hy)] at h
  have ax := v.bd x (sub.subset List.mem_cons_self)
  have ay := v.bd y (sub.subset (by simp))
  have ne : x ≠ y := by
    intro e
    have hp := v.pair x y sub
    rw [← e, Nat.or_self, hx x List.mem_cons_self] at hp
    omega
  omega

theorem tree_sound (fuel : Nat) (W : List Nat) (D need : Nat) (c : Tree8)
    (h : check8 fuel W D need c = true)
    (rests : ∀ a ∈ tasks8 fuel c, Complete a.1 a.2.1 a.2.2)
    (done : ∀ S ∈ leaves8 fuel W need c, DoneAt S) : Complete W D need := by
  induction fuel generalizing W D need c with
  | zero => simp [check8] at h
  | succ n ih =>
    cases c with
    | cut U E r =>
      simp only [check8,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      exact rests (W,D,need) (by simp [tasks8])
    | bad V Q =>
      intro X Z k v o _ _ _ _ _
      exact False.elim (shrink8_no o.prefix.prefix (fun m hm => v.bd m (by simp [hm])) h)
    | step kids colors =>
      intro X Z k v o s a b req domain
      cases X with
      | nil =>
        have z : need = 0 := by simpa using req
        simp only [List.append_nil] at v s ⊢
        exact done W (by simp [leaves8,z]) Z k v s b
      | cons x X =>
        simp only [check8,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.all_eq_true] at h
        rcases h with len|⟨left,right⟩
        · have len' := v.len
          simp only [List.length_append,List.length_cons] at len'
          omega
        have lt := strict8 v s a
        obtain ⟨⟨m,t⟩,ht,eq⟩ := List.mem_map.mp (rest_mem v req domain lt _ left)
        change m = x at eq
        subst m
        have sub : ∀ y ∈ X, (down8 W D x).testBit y = true := by
          intro y hy
          apply limit_mem (saved_smaller (domain y (.tail _ hy)) (lt y hy))
            (v.bd x (by simp)) (v.bd y (by simp [hy])) (fun w hw => v.bd w (by simp [hw]))
          intro w hw
          exact v.triple w x y (((List.singleton_sublist.mpr hw).append
            ((List.singleton_sublist.mpr hy).cons_cons x)).trans (List.sublist_append_left _ _))
        have eq : W++(x::X)++Z = W++[x]++X++Z := by simp
        rw [eq] at v o s ⊢
        apply ih (W++[x]) (down8 W D x) (need-1) t (right (x,t) ht) _ _ X Z k v o s
          (fun y hy => a y (.tail _ hy)) b (by simp only [List.length_cons] at req; omega) sub
        · intro r hr
          exact rests r (by rw [tasks8]; exact List.mem_flatMap.mpr ⟨(x,t),ht,hr⟩)
        · intro S hs
          apply done
          have go : S ∈ kids.flatMap (fun a => leaves8 n (W++[a.1]) (need-1) a.2) :=
            List.mem_flatMap.mpr ⟨(x,t),ht,hs⟩
          simp only [leaves8]
          split
          · exact List.mem_cons_of_mem _ go
          · exact go
end EightB
#print axioms EightB.tree_sound
