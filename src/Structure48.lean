module
public import Relabel48
public import Front21
@[expose] public section

/-!
In the [3,12,48] case the first three masks are disjoint pairs.
Any overlapping pair would allow row 2 to be 5 instead of 12.
A fourth pair must be 192 and no fifth one can occur.
-/
namespace Review75
open Phase72 Phase73 Review72 Review74 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
theorem remaining48 (d : Nat) (T P : List Nat)
    (h : go (fun l => decide (l = P ++ (d::T))) 14 [] rowPool 40 = true)
    (heavy : ¬ pc 8 d ≤ 2) : ∀ m ∈ (d::T), 3 ≤ pc 8 m := by
  obtain ⟨_,ord,bd,_,_,_⟩ := from_root _ h
  have sub := (List.sublist_append_right P (d::T)).subset
  intro m hm
  rcases List.mem_cons.mp hm with rfl | mm
  · omega
  · have q := (List.pairwise_cons.mp (rowSorted_suffix ord)).1 m mm
    have := row_mono (bd d (sub List.mem_cons_self)) (bd m (sub (List.mem_cons_of_mem d mm))) q
    omega

theorem pairOnly48 (d : Nat) (T : List Nat) (opt : Optimal (3::12::48::d::T))
    (h : go (fun l => decide (l = 3::12::48::d::T)) 14 [] rowPool 40 = true)
    (light : pc 8 d ≤ 2) : d = 192 := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail ord))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, pc 8 x.val ≤ 2 → rowKey 48 ≤ rowKey x.val →
     5 ≤ pc 8 (3 ||| 12 ||| x.val) →
     5 ≤ pc 8 (3 ||| 48 ||| x.val) →
     5 ≤ pc 8 (12 ||| 48 ||| x.val) →
     x.val = 192 ∨ x.val ∈ otherPair48 := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  rcases test ⟨d,bd d (by simp)⟩ light low
      (tr 3 12 d (((q.cons 48).cons_cons 12).cons_cons 3))
      (tr 3 48 d (((q.cons_cons 48).cons 12).cons_cons 3))
      (tr 12 48 d (((q.cons_cons 48).cons_cons 12).cons 3)) with e|m
  · exact e
  · obtain ⟨W,J,D,w,j,e,lt⟩ := lowerPair48 d m
    exfalso
    apply optimal_relabel _ _ J opt (w.append_right T) j
    rw [List.map_append,e,List.map_append]
    exact smaller_append21 _ _ _ (List.map rowKey (d::T)) lt

theorem pairshape48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    ∃ A U : List Nat, 3::12::48::T = A ++ U ∧
      A ∈ [[3,12,48],[3,12,48,192]] ∧ ∀ m ∈ U, 3 ≤ pc 8 m := by
  have len := (from_root _ h).1
  cases T with
  | nil => simp at len
  | cons d T =>
    by_cases hd : pc 8 d ≤ 2
    · have e := pairOnly48 d T opt h hd
      subst d
      cases T with
      | nil => simp at len
      | cons f T =>
        obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
        have low := (List.pairwise_cons.mp (rowSorted_tail
          (rowSorted_tail (rowSorted_tail ord)))).1 f List.mem_cons_self
        have test : ∀ x : Fin 256, rowKey 192 ≤ rowKey x.val →
            5 ≤ pc 8 (3 ||| 192 ||| x.val) → ¬ pc 8 x.val ≤ 2 := by decide +kernel
        have q : [f].Sublist (f::T) := List.singleton_sublist.mpr List.mem_cons_self
        have heavy := test ⟨f,bd f (by simp)⟩ low
          (tr 3 192 f ((((q.cons_cons 192).cons 48).cons 12).cons_cons 3))
        exact ⟨[3,12,48,192],f::T,rfl,by decide,remaining48 f T [3,12,48,192] h heavy⟩
    · exact ⟨[3,12,48],d::T,rfl,by decide,remaining48 d T [3,12,48] h hd⟩

theorem total48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    38 ≤ cost 8 (3::12::48::T) ∧ cost 8 (3::12::48::T) ≤ 40 := by
  obtain ⟨len,_,_,_,cap,_⟩ := from_root _ h
  refine ⟨?_,cap⟩
  obtain ⟨A,U,eq,mem,w⟩ := pairshape48 T opt h
  rw [eq,List.length_append] at len
  rw [eq,cost_append]
  have lo := (cost_lower 8 3 U w).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change 3 + U.length = 14 at len
    change 38 ≤ 6 + cost 8 U
    omega
  · change 4 + U.length = 14 at len
    change 38 ≤ 8 + cost 8 U
    omega

/-! Split the sorted suffix first at weight four, then at the highest
bit among the triples. No disjointness of mask values is assumed. -/
theorem split48 (U : List Nat) (k : Nat) (ord : RowSorted U) :
    ∃ A B : List Nat, U = A ++ B ∧ (∀ m ∈ A, rowKey m < k) ∧ (∀ m ∈ B, k ≤ rowKey m) := by
  induction U with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a U ih =>
    by_cases q : rowKey a < k
    · obtain ⟨A,B,e,x,y⟩ := ih (rowSorted_tail ord)
      refine ⟨a::A,B,by rw [e]; rfl,?_,y⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|h
      · exact q
      · exact x m h
    · refine ⟨[],a::U,rfl,by simp,?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|h
      · omega
      · exact Nat.le_trans (Nat.le_of_not_lt q) ((List.pairwise_cons.mp ord).1 m h)

theorem pieces48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    ∃ P X Y Z : List Nat, 3::12::48::T = P ++ X ++ Y ++ Z ∧
      P ∈ [[3,12,48],[3,12,48,192]] ∧
      (∀ m ∈ X, pc 8 m = 3 ∧ m < 128) ∧ (∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) ∧
      (∀ m ∈ Z, 4 ≤ pc 8 m) ∧ cost 8 Z + 2 ≤ 3 * Z.length + P.length ∧
      Z.length + 2 ≤ P.length := by
  obtain ⟨len,ord,bd,_,cap,_⟩ := from_root _ h
  obtain ⟨P,U,eq,mem,w⟩ := pairshape48 T opt h
  rw [eq] at ord bd
  have uord := rowSorted_suffix ord
  obtain ⟨A,Z,eqU,wa,wz⟩ := split48 U 1024 uord
  rw [eqU] at uord w bd
  obtain ⟨X,Y,eqA,wx,wy⟩ := split48 A 896 (List.pairwise_append.mp uord).1
  have trip (m : Nat) (hm : m ∈ A) : pc 8 m = 3 := by
    have a := wa m hm
    have := w m (List.mem_append_left Z hm)
    unfold rowKey at a
    omega
  have quad (m : Nat) (hm : m ∈ Z) : 4 ≤ pc 8 m := by
    have a := wz m hm
    have := bd m (List.mem_append_right P (List.mem_append_right A hm))
    unfold rowKey at a
    omega
  have costP : cost 8 P = 2 * P.length := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have costA := (cost_lower 8 3 A (fun m hm => Nat.le_of_eq (trip m hm).symm)).1
  have costZ := (cost_lower 8 4 Z quad).1
  rw [eq,eqU,cost_append,cost_append,costP] at cap
  rw [eq,eqU,List.length_append,List.length_append] at len
  refine ⟨P,X,Y,Z,by rw [eq,eqU,eqA,List.append_assoc P,List.append_assoc P,List.append_assoc X],
    mem,?_,?_,quad,by omega,by omega⟩
  · intro m hm
    have x := wx m hm
    have t := trip m (by rw [eqA]; exact List.mem_append_left Y hm)
    unfold rowKey at x
    exact ⟨t,by omega⟩
  · intro m hm
    have y := wy m hm
    have t := trip m (by rw [eqA]; exact List.mem_append_right X hm)
    unfold rowKey at y
    exact ⟨t,by omega⟩

end Review75
#print axioms Review75.pairshape48
#print axioms Review75.total48
#print axioms Review75.pieces48
