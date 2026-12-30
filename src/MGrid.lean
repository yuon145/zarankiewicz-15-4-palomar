module
public import MPair
@[expose] public section

namespace Middle
open Z15 Deletion Nine

theorem triples {M : Mat} {p q r j : I} (h : j ∈ tripleCols M p q r) :
    M p j = true ∧ M q j = true ∧ M r j = true := by
  simp only [tripleCols,common,List.mem_filter,Bool.and_eq_true] at h
  exact ⟨h.1.2.1,h.1.2.2,h.2⟩

/-- Simultaneous saturation on the two sides of a missing 12-by-12
incidence would give a 6-by-6 grid with too many row-pair incidences. -/
theorem no_cross {M : Mat} (h : Regular M 12 12)
    (a x y z u v : I) (xy : x ≠ y) (zu : z ≠ u) (zv : z ≠ v) (uv : u ≠ v)
    (au : M a u = false) (av : M a v = false) (az : M a z = false)
    (xz : M x z = false) (yz : M y z = false)
    (xu : M x u = true) (xv : M x v = true)
    (yu : M y u = true) (yv : M y v = true)
    (lx : (tripleCols (transpose M) z u v).length = 6)
    (ly : (tripleCols M a x y).length = 6) : False := by
  let X := tripleCols (transpose M) z u v
  let Y := tripleCols M a x y
  have nx : X.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have ny : Y.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have tight := (triple_equality _ (safe_transpose M h.1.1) h.2.1.1 z u v zu zv.symm uv.symm lx).1
  apply no_grid M X Y nx ny lx ly
  · intro j hj
    have a1 := (triples hj).1
    apply tight j
    rw [(nodupOthers z u).mem_erase_iff,memOthers]
    exact ⟨fun e => by subst j; simp [av] at a1,
      fun e => by subst j; simp [az] at a1,fun e => by subst j; simp [au] at a1⟩
  · intro i hi k hk ik
    have iZ : M i z = true := (triples hi).1
    have kZ : M k z = true := (triples hk).1
    have iX : i ≠ x := fun e => by subst i; simp [xz] at iZ
    have iY : i ≠ y := fun e => by subst i; simp [yz] at iZ
    have kX : k ≠ x := fun e => by subst k; simp [xz] at kZ
    have kY : k ≠ y := fun e => by subst k; simp [yz] at kZ
    have bound := (noFour_iff M).mp h.1.1 x y i k xy iX iY kX kY ik
    let W := (Y.filter (M i)).filter (M k)
    have sub (j : I) (hj : j ∈ W) : j ∈ Y := (List.mem_filter.mp (List.mem_filter.mp hj).1).1
    have unu : u ∉ W := fun hu => Bool.noConfusion (au.symm.trans (triples (sub _ hu)).1)
    have unv : v ∉ W := fun hv => Bool.noConfusion (av.symm.trans (triples (sub _ hv)).1)
    have nd : (u::v::W).Nodup :=
      List.nodup_cons.mpr ⟨by simp [uv,unu],List.nodup_cons.mpr
        ⟨unv,List.filter_sublist.nodup (List.filter_sublist.nodup ny)⟩⟩
    have incl : (u::v::W) ⊆ (tripleCols M x y i).filter (M k) := by
      intro j hj
      simp only [List.mem_cons] at hj
      simp only [tripleCols,common,List.mem_filter,Bool.and_eq_true]
      rcases hj with rfl|rfl|m
      · exact ⟨⟨⟨memAll _,xu,yu⟩,(triples hi).2.1⟩,(triples hk).2.1⟩
      · exact ⟨⟨⟨memAll _,xv,yv⟩,(triples hi).2.2⟩,(triples hk).2.2⟩
      · exact ⟨⟨⟨memAll _,(triples (sub j m)).2⟩,(List.mem_filter.mp (List.mem_filter.mp m).1).2⟩,
          (List.mem_filter.mp m).2⟩
    have len := Nat.le_trans (nd.length_le_of_subset incl) bound
    rw [List.length_cons,List.length_cons] at len
    rw [← filter_row,count_bit]
    change W.length ≤ 1
    omega
end Middle
#print axioms Middle.no_cross
