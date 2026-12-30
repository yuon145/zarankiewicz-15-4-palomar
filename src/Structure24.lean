module
public import Force37
@[expose] public section

/-! Pair rows precede all larger weights. Determine the possible initial
pair patterns using triple unions and explicit relabellings. -/
namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem remaining24 (d : Nat) (T P : List Nat)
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
theorem pairs3_5_24 (d : Nat) (T : List Nat) (opt : Optimal (3::5::24::d::T))
    (h : go (fun l => decide (l = 3::5::24::d::T)) 14 [] rowPool 40 = true) (light : pc 8 d ≤ 2) :
    d ∈ [40,96] := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail (ord)))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, pc 8 x.val ≤ 2 → rowKey 24 ≤ rowKey x.val →
     5 ≤ pc 8 (3 ||| 5 ||| x.val) →
     5 ≤ pc 8 (3 ||| 24 ||| x.val) →
     5 ≤ pc 8 (5 ||| 24 ||| x.val) →
     x.val ∈ [40,48,72,80,96,136,144,160,192] := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  have e : d ∈ [40,48,72,80,96,136,144,160,192] := test ⟨d,bd d (by simp)⟩ light low
     (tr 3 5 d (((q.cons 24).cons_cons 5).cons_cons 3))
     (tr 3 24 d (((q.cons_cons 24).cons 5).cons_cons 3))
     (tr 5 24 d (((q.cons_cons 24).cons_cons 5).cons 3))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · exfalso
    have e : ([3,5,24,48] : List Nat).map (remask [0,1,2,4,3,5,6,7]) = [3,5,24,40] := by decide +kernel
    have w : ([3,5,24,48] : List Nat).Perm [3,5,24,48] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,4,3,5,6,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,72] : List Nat).map (remask [0,1,2,3,4,6,5,7]) = [3,5,24,40] := by decide +kernel
    have w : ([3,5,24,72] : List Nat).Perm [3,5,24,72] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,6,5,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,80] : List Nat).map (remask [0,1,2,3,4,6,5,7]) = [3,5,24,48] := by decide +kernel
    have w : ([3,5,24,80] : List Nat).Perm [3,5,24,80] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,6,5,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · decide
  · exfalso
    have e : ([3,5,24,136] : List Nat).map (remask [0,1,2,3,4,5,7,6]) = [3,5,24,72] := by decide +kernel
    have w : ([3,5,24,136] : List Nat).Perm [3,5,24,136] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,5,7,6] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,144] : List Nat).map (remask [0,1,2,3,4,5,7,6]) = [3,5,24,80] := by decide +kernel
    have w : ([3,5,24,144] : List Nat).Perm [3,5,24,144] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,5,7,6] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,160] : List Nat).map (remask [0,1,2,3,4,5,7,6]) = [3,5,24,96] := by decide +kernel
    have w : ([3,5,24,160] : List Nat).Perm [3,5,24,160] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,5,7,6] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,192] : List Nat).map (remask [0,1,2,3,4,6,5,7]) = [3,5,24,160] := by decide +kernel
    have w : ([3,5,24,192] : List Nat).Perm [3,5,24,192] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,6,5,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
theorem pairs3_5_24_40 (d : Nat) (T : List Nat) (_opt : Optimal (3::5::24::40::d::T))
    (h : go (fun l => decide (l = 3::5::24::40::d::T)) 14 [] rowPool 40 = true) (light : pc 8 d ≤ 2) :
    d ∈ [192] := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail (rowSorted_tail (ord))))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, pc 8 x.val ≤ 2 → rowKey 40 ≤ rowKey x.val →
     5 ≤ pc 8 (3 ||| 5 ||| x.val) →
     5 ≤ pc 8 (3 ||| 24 ||| x.val) →
     5 ≤ pc 8 (3 ||| 40 ||| x.val) →
     5 ≤ pc 8 (5 ||| 24 ||| x.val) →
     5 ≤ pc 8 (5 ||| 40 ||| x.val) →
     5 ≤ pc 8 (24 ||| 40 ||| x.val) →
     x.val ∈ [192] := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  have e : d ∈ [192] := test ⟨d,bd d (by simp)⟩ light low
     (tr 3 5 d ((((q.cons 40).cons 24).cons_cons 5).cons_cons 3))
     (tr 3 24 d ((((q.cons 40).cons_cons 24).cons 5).cons_cons 3))
     (tr 3 40 d ((((q.cons_cons 40).cons 24).cons 5).cons_cons 3))
     (tr 5 24 d ((((q.cons 40).cons_cons 24).cons_cons 5).cons 3))
     (tr 5 40 d ((((q.cons_cons 40).cons 24).cons_cons 5).cons 3))
     (tr 24 40 d ((((q.cons_cons 40).cons_cons 24).cons 5).cons 3))
  exact e
theorem pairs3_5_24_96 (d : Nat) (T : List Nat) (opt : Optimal (3::5::24::96::d::T))
    (h : go (fun l => decide (l = 3::5::24::96::d::T)) 14 [] rowPool 40 = true) (light : pc 8 d ≤ 2) :
    d ∈ [] := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail (rowSorted_tail (ord))))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, pc 8 x.val ≤ 2 → rowKey 96 ≤ rowKey x.val →
     5 ≤ pc 8 (3 ||| 5 ||| x.val) →
     5 ≤ pc 8 (3 ||| 24 ||| x.val) →
     5 ≤ pc 8 (3 ||| 96 ||| x.val) →
     5 ≤ pc 8 (5 ||| 24 ||| x.val) →
     5 ≤ pc 8 (5 ||| 96 ||| x.val) →
     5 ≤ pc 8 (24 ||| 96 ||| x.val) →
     x.val ∈ [136,144,160,192] := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  have e : d ∈ [136,144,160,192] := test ⟨d,bd d (by simp)⟩ light low
     (tr 3 5 d ((((q.cons 96).cons 24).cons_cons 5).cons_cons 3))
     (tr 3 24 d ((((q.cons 96).cons_cons 24).cons 5).cons_cons 3))
     (tr 3 96 d ((((q.cons_cons 96).cons 24).cons 5).cons_cons 3))
     (tr 5 24 d ((((q.cons 96).cons_cons 24).cons_cons 5).cons 3))
     (tr 5 96 d ((((q.cons_cons 96).cons 24).cons_cons 5).cons 3))
     (tr 24 96 d ((((q.cons_cons 96).cons_cons 24).cons 5).cons 3))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl
  · exfalso
    have e : ([3,5,24,136,96] : List Nat).map (remask [0,1,2,3,4,5,7,6]) = [3,5,24,72,160] := by decide +kernel
    have w : ([3,5,24,136,96] : List Nat).Perm [3,5,24,96,136] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,5,7,6] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,144,96] : List Nat).map (remask [0,1,2,3,4,5,7,6]) = [3,5,24,80,160] := by decide +kernel
    have w : ([3,5,24,144,96] : List Nat).Perm [3,5,24,96,144] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,5,7,6] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,96,24,160] : List Nat).map (remask [0,1,2,5,6,3,4,7]) = [3,5,24,96,136] := by decide +kernel
    have w : ([3,5,96,24,160] : List Nat).Perm [3,5,24,96,160] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,5,6,3,4,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
  · exfalso
    have e : ([3,5,24,96,192] : List Nat).map (remask [0,1,2,3,4,6,5,7]) = [3,5,24,96,160] := by decide +kernel
    have w : ([3,5,24,96,192] : List Nat).Perm [3,5,24,96,192] := by decide +kernel
    apply optimal_relabel _ _ [0,1,2,3,4,6,5,7] opt (w.append_right T) (by decide +kernel)
    rw [List.map_append,e]
    simp [smaller]; left; decide
theorem pairs3_5_24_40_192 (d : Nat) (T : List Nat) (_opt : Optimal (3::5::24::40::192::d::T))
    (h : go (fun l => decide (l = 3::5::24::40::192::d::T)) 14 [] rowPool 40 = true) (light : pc 8 d ≤ 2) :
    d ∈ [] := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail (rowSorted_tail (rowSorted_tail (ord)))))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, pc 8 x.val ≤ 2 → rowKey 192 ≤ rowKey x.val →
     5 ≤ pc 8 (3 ||| 5 ||| x.val) →
     5 ≤ pc 8 (3 ||| 24 ||| x.val) →
     5 ≤ pc 8 (3 ||| 40 ||| x.val) →
     5 ≤ pc 8 (3 ||| 192 ||| x.val) →
     5 ≤ pc 8 (5 ||| 24 ||| x.val) →
     5 ≤ pc 8 (5 ||| 40 ||| x.val) →
     5 ≤ pc 8 (5 ||| 192 ||| x.val) →
     5 ≤ pc 8 (24 ||| 40 ||| x.val) →
     5 ≤ pc 8 (24 ||| 192 ||| x.val) →
     5 ≤ pc 8 (40 ||| 192 ||| x.val) →
     x.val ∈ [] := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  have e : d ∈ [] := test ⟨d,bd d (by simp)⟩ light low
     (tr 3 5 d (((((q.cons 192).cons 40).cons 24).cons_cons 5).cons_cons 3))
     (tr 3 24 d (((((q.cons 192).cons 40).cons_cons 24).cons 5).cons_cons 3))
     (tr 3 40 d (((((q.cons 192).cons_cons 40).cons 24).cons 5).cons_cons 3))
     (tr 3 192 d (((((q.cons_cons 192).cons 40).cons 24).cons 5).cons_cons 3))
     (tr 5 24 d (((((q.cons 192).cons 40).cons_cons 24).cons_cons 5).cons 3))
     (tr 5 40 d (((((q.cons 192).cons_cons 40).cons 24).cons_cons 5).cons 3))
     (tr 5 192 d (((((q.cons_cons 192).cons 40).cons 24).cons_cons 5).cons 3))
     (tr 24 40 d (((((q.cons 192).cons_cons 40).cons_cons 24).cons 5).cons 3))
     (tr 24 192 d (((((q.cons_cons 192).cons 40).cons_cons 24).cons 5).cons 3))
     (tr 40 192 d (((((q.cons_cons 192).cons_cons 40).cons 24).cons 5).cons 3))
  exact e

theorem pairshape (T : List Nat) (opt : Optimal (3::5::24::T))
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    ∃ A U : List Nat, 3::5::24::T = A ++ U ∧
      A ∈ [[3,5,24],[3,5,24,40],[3,5,24,96],[3,5,24,40,192]] ∧
      ∀ m ∈ U, 3 ≤ pc 8 m := by
  have len := (from_root _ h).1
  cases T with
  | nil => simp at len
  | cons d T =>
    by_cases hd : pc 8 d ≤ 2
    · have e := pairs3_5_24 d T opt h hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      cases T with
      | nil => simp at len
      | cons f T =>
        rcases e with rfl|rfl
        · by_cases hf : pc 8 f ≤ 2
          · have q := pairs3_5_24_40 f T opt h hf
            simp only [List.mem_singleton] at q
            subst f
            cases T with
            | nil => simp at len
            | cons g T =>
              have heavy : ¬ pc 8 g ≤ 2 := fun hg =>
                List.not_mem_nil (pairs3_5_24_40_192 g T opt h hg)
              exact ⟨[3,5,24,40,192],g::T,rfl,by decide,remaining24 g T [3,5,24,40,192] h heavy⟩
          · exact ⟨[3,5,24,40],f::T,rfl,by decide,remaining24 f T [3,5,24,40] h hf⟩
        · have heavy : ¬ pc 8 f ≤ 2 := fun hf =>
            List.not_mem_nil (pairs3_5_24_96 f T opt h hf)
          exact ⟨[3,5,24,96],f::T,rfl,by decide,remaining24 f T [3,5,24,96] h heavy⟩
    · exact ⟨[3,5,24],d::T,rfl,by decide,remaining24 d T [3,5,24] h hd⟩

/-! Five pairs leave nine rows. A triple meeting the two stars in
at most one bit each has to use at least one of the final two columns.
Those columns have only four slots each, so cost 37 is impossible. -/
theorem total24 (T : List Nat) (opt : Optimal (3::5::24::T))
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    38 ≤ cost 8 (3::5::24::T) ∧ cost 8 (3::5::24::T) ≤ 40 := by
  obtain ⟨len,_,bd,cols,cap,tr⟩ := from_root _ h
  refine ⟨?_,cap⟩
  obtain ⟨A,U,eq,mem,w⟩ := pairshape T opt h
  rw [eq] at len bd cols tr ⊢
  rw [cost_append]
  rw [List.length_append] at len
  have small := fun m hm => bd m ((List.sublist_append_right A U).subset hm)
  obtain ⟨lo,each⟩ := cost_lower 8 3 U w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · change 3 + U.length = 14 at len
    change 38 ≤ 6 + cost 8 U
    omega
  · change 4 + U.length = 14 at len
    change 38 ≤ 8 + cost 8 U
    omega
  · change 4 + U.length = 14 at len
    change 38 ≤ 8 + cost 8 U
    omega
  · change 5 + U.length = 14 at len
    change 38 ≤ 10 + cost 8 U
    apply Nat.le_of_not_gt
    intro insufficient
    have test : ∀ x : Fin 256, pc 8 x.val = 3 →
        5 ≤ pc 8 (3 ||| 5 ||| x.val) → 5 ≤ pc 8 (24 ||| 40 ||| x.val) →
        1 ≤ bit x.val 6 + bit x.val 7 := by decide +kernel
    have lim := sm_mono (L := U) (f := fun _ => 1) (g := fun m => bit m 6 + bit m 7)
      (by
        intro m hm
        have q := (List.singleton_sublist.mpr hm).cons 192
        have wm := w m hm
        have em := each m hm
        exact test ⟨m,small m hm⟩ (by dsimp; omega)
          (tr 3 5 m ((((q.cons 40).cons 24).cons_cons 5).cons_cons 3))
          (tr 24 40 m ((((q.cons_cons 40).cons_cons 24).cons 5).cons 3)))
    rw [sm_const, sm_add, ← countCol_sum, ← countCol_sum] at lim
    have c6 := cols 6 (by decide)
    have c7 := cols 7 (by decide)
    change countCol (3::5::24::40::192::U) 6 ≤ 5 at c6
    change countCol (3::5::24::40::192::U) 7 ≤ 5 at c7
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,sm_cons,sm_cons,← countCol_sum] at c6 c7
    change 0 + (0 + (0 + (0 + (1 + countCol U 6)))) ≤ 5 at c6
    change 0 + (0 + (0 + (0 + (1 + countCol U 7)))) ≤ 5 at c7
    omega

/-! A triple crossing the groups {0,1,2}, {3,4}, {5,6,7} must occur
when all the remaining rows have at least three bits. Otherwise each
triple spends two high bits, except at most one triple using both
middle bits. Relabelling lowers such a crossing to either 41 or 42. -/
def crosses24 : List Nat := [41, 42, 44, 49, 50, 52, 73, 74, 76, 81, 82, 84, 137, 138, 140, 145, 146, 148]
def double24 : List Nat := [56,88,152]

theorem cross_perm24 (m : Nat) (hm : m ∈ crosses24) :
    ∃ W J : List Nat, ∃ r : Nat, W.Perm [3,5,24,m] ∧ J.Perm (List.range 8) ∧
      W.map (remask J) = [3,5,24,r] ∧ rowKey r ≤ rowKey 42 := by
  simp only [crosses24,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3, 5, 24, 41],[0, 1, 2, 3, 4, 5, 6, 7],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 42],[0, 1, 2, 3, 4, 5, 6, 7],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 44],[0, 2, 1, 3, 4, 5, 6, 7],42,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 49],[0, 1, 2, 4, 3, 5, 6, 7],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 50],[0, 1, 2, 4, 3, 5, 6, 7],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 52],[0, 2, 1, 4, 3, 5, 6, 7],42,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 73],[0, 1, 2, 3, 4, 6, 5, 7],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 74],[0, 1, 2, 3, 4, 6, 5, 7],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 76],[0, 2, 1, 3, 4, 6, 5, 7],42,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 81],[0, 1, 2, 4, 3, 6, 5, 7],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 82],[0, 1, 2, 4, 3, 6, 5, 7],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 84],[0, 2, 1, 4, 3, 6, 5, 7],42,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 137],[0, 1, 2, 3, 4, 7, 5, 6],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 138],[0, 1, 2, 3, 4, 7, 5, 6],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 140],[0, 2, 1, 3, 4, 7, 5, 6],42,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 145],[0, 1, 2, 4, 3, 7, 5, 6],41,by decide +kernel⟩
  · exact ⟨[3, 5, 24, 146],[0, 1, 2, 4, 3, 7, 5, 6],42,by decide +kernel⟩
  · exact ⟨[5, 3, 24, 148],[0, 2, 1, 4, 3, 7, 5, 6],42,by decide +kernel⟩

theorem cross_exists24 (T : List Nat)
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true)
    (w : ∀ m ∈ T, 3 ≤ pc 8 m) : ∃ m ∈ T, m ∈ crosses24 := by
  obtain ⟨len,_,bd,cols,cap,tr⟩ := from_root _ h
  have sz : T.length = 11 := by simp only [List.length_cons] at len; omega
  have sub : T.Sublist (3::5::24::T) := List.sublist_append_right [3,5,24] T
  have forbid : ∀ m ∈ double24, ∀ n ∈ double24, pc 8 (24 ||| m ||| n) < 5 :=
    by decide +kernel
  have lim : sm T (fun m => if m ∈ double24 then 1 else 0) ≤ 1 := by
    apply sum_pair _ _ (by omega)
    intro m n ms
    by_cases hm : m ∈ double24
    · by_cases hn : n ∈ double24
      · have pair := tr 24 m n (((ms.cons_cons 24).cons 5).cons 3)
        exact (Nat.not_le_of_gt (forbid m hm n hn) pair).elim
      · simp [hm,hn]
    · simp [hm]; split <;> decide
  have rest (k : Nat) (hk : k < 8) : countCol T k ≤ 5 :=
    Nat.le_trans (List.Sublist.length_le (sub.filter _)) (cols k hk)
  have test : ∀ x : Fin 256, 3 ≤ pc 8 x.val →
      5 ≤ pc 8 (3 ||| 5 ||| x.val) → 5 ≤ pc 8 (3 ||| 24 ||| x.val) →
      5 ≤ pc 8 (5 ||| 24 ||| x.val) → x.val ∉ crosses24 →
      8 ≤ 2 * pc 8 x.val + (bit x.val 5 + bit x.val 6 + bit x.val 7) +
        (if x.val ∈ double24 then 1 else 0) := by decide +kernel
  apply Classical.byContradiction
  intro bad
  have bound := sm_mono (L := T) (f := fun _ => 8)
    (g := fun m => 2 * pc 8 m + (bit m 5 + bit m 6 + bit m 7) +
      (if m ∈ double24 then 1 else 0))
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact test ⟨m,bd m (sub.subset hm)⟩ (w m hm)
        (tr 3 5 m (((q.cons 24).cons_cons 5).cons_cons 3))
        (tr 3 24 m (((q.cons_cons 24).cons 5).cons_cons 3))
        (tr 5 24 m (((q.cons_cons 24).cons_cons 5).cons 3))
        (fun yes => bad ⟨m,hm,yes⟩))
  rw [sm_const,sm_add,sm_add,sm_mul,sm_add,sm_add,← countCol_sum,
    ← countCol_sum,← countCol_sum,sz] at bound
  rw [cost_cons,cost_cons,cost_cons] at cap
  change 2 + (2 + (2 + sm T (pc 8))) ≤ 40 at cap
  have := rest 5 (by decide)
  have := rest 6 (by decide)
  have := rest 7 (by decide)
  omega

theorem force24 (d : Nat) (T : List Nat) (opt : Optimal (3::5::24::d::T))
    (h : go (fun l => decide (l = 3::5::24::d::T)) 14 [] rowPool 40 = true) :
    d ∈ [40,41,42,96] := by
  by_cases light : pc 8 d ≤ 2
  · have e := pairs3_5_24 d T opt h light
    simp only [List.mem_cons,List.not_mem_nil,or_false] at *
    exact e.elim Or.inl (fun r => Or.inr (Or.inr (Or.inr r)))
  have limit : rowKey d ≤ rowKey 42 := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨m,hm,cm⟩ := cross_exists24 (d::T) h (remaining24 d T [3,5,24] h light)
    obtain ⟨W,J,r,w,j,e,le⟩ := cross_perm24 m cm
    apply optimal_relabel _ _ J opt ((w.append_right ((d::T).erase m)).trans
      ((((List.perm_cons_erase hm).symm.cons 24).cons 5).cons 3)) j
    rw [List.map_append,e]
    simp [smaller,Nat.lt_of_le_of_lt le lt]
  obtain ⟨_,_,bd,_,_,tr⟩ := from_root _ h
  have test : ∀ x : Fin 256, ¬ pc 8 x.val ≤ 2 → rowKey x.val ≤ rowKey 42 →
      5 ≤ pc 8 (3 ||| 5 ||| x.val) → 5 ≤ pc 8 (3 ||| 24 ||| x.val) →
      5 ≤ pc 8 (5 ||| 24 ||| x.val) → x.val ∈ [40,41,42,96] := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  exact test ⟨d,bd d (by simp)⟩ light limit
    (tr 3 5 d (((q.cons 24).cons_cons 5).cons_cons 3))
    (tr 3 24 d (((q.cons_cons 24).cons 5).cons_cons 3))
    (tr 5 24 d (((q.cons_cons 24).cons_cons 5).cons 3))


/-! Split the sorted suffix first at weight four, then at the highest
bit among the triples. No disjointness of mask values is assumed. -/
theorem split24 (U : List Nat) (k : Nat) (ord : RowSorted U) :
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

theorem pieces24 (T : List Nat) (opt : Optimal (3::5::24::T))
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    ∃ P X Y Z : List Nat, 3::5::24::T = P ++ X ++ Y ++ Z ∧
      P ∈ [[3,5,24],[3,5,24,40],[3,5,24,96],[3,5,24,40,192]] ∧
      (∀ m ∈ X, pc 8 m = 3 ∧ m < 128) ∧ (∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) ∧
      (∀ m ∈ Z, 4 ≤ pc 8 m) ∧ cost 8 Z + 2 ≤ 3 * Z.length + P.length ∧
      Z.length + 2 ≤ P.length := by
  obtain ⟨len,ord,bd,_,cap,_⟩ := from_root _ h
  obtain ⟨P,U,eq,mem,w⟩ := pairshape T opt h
  rw [eq] at ord bd
  have uord := rowSorted_suffix ord
  obtain ⟨A,Z,eqU,wa,wz⟩ := split24 U 1024 uord
  rw [eqU] at uord w bd
  obtain ⟨X,Y,eqA,wx,wy⟩ := split24 A 896 (List.pairwise_append.mp uord).1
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
    rcases mem with rfl|rfl|rfl|rfl <;> decide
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

/-! After the first two rows, all twelve remaining masks must touch
at least two of bits 3 to 7. The five column capacities sum to 25,
so at most one additional bit can be spent there. -/
def up24 (m : Nat) := bit m 3 + bit m 4 + bit m 5 + bit m 6 + bit m 7 - 2

theorem high24 (T : List Nat)
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    sm (3::5::24::T) up24 ≤ 1 := by
  obtain ⟨len,_,bd,cols,_,tr⟩ := from_root _ h
  have sub := List.sublist_append_right [3,5] (24::T)
  have rest (k : Nat) (hk : k < 8) : countCol (24::T) k ≤ 5 :=
    Nat.le_trans (List.Sublist.length_le (sub.filter _)) (cols k hk)
  have test : ∀ x : Fin 256, 5 ≤ pc 8 (3 ||| 5 ||| x.val) →
      2 + up24 x.val ≤ bit x.val 3 + bit x.val 4 + bit x.val 5 + bit x.val 6 + bit x.val 7 :=
    by decide +kernel
  have bound := sm_mono (L := 24::T) (f := fun m => 2 + up24 m)
    (g := fun m => bit m 3 + bit m 4 + bit m 5 + bit m 6 + bit m 7)
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact test ⟨m,bd m (sub.subset hm)⟩ (tr 3 5 m ((q.cons_cons 5).cons_cons 3)))
  rw [sm_add,sm_const,sm_add,sm_add,sm_add,sm_add,
    ← countCol_sum,← countCol_sum,← countCol_sum,← countCol_sum,← countCol_sum] at bound
  rw [sm_cons,sm_cons,show up24 3 = 0 by decide,show up24 5 = 0 by decide]
  rw [List.length_cons,List.length_cons] at len
  have := rest 3 (by decide)
  have := rest 4 (by decide)
  have := rest 5 (by decide)
  have := rest 6 (by decide)
  have := rest 7 (by decide)
  omega
end Phase75
