module
public import WValid
@[expose] public section


/-!
Transfer from an indexed residual rectangle to the relaxed zero-mask
search. Distinctness of row *positions* in pair and triple tests comes
from R.Nodup, including when multiple row masks coincide. The width-free
Boolean digit identity is reused from the previous projection.
-/
namespace Nine.Wide
open Z15 Deletion EncodeTail MasksTail Digits

theorem pop_zeros11 (M : Mat) (C : List I) (lc : C.length = 11) (i : I) :
    pc (miss M C i) + row M C i = 11 := by
  rw [pc,miss,pop_map _ _ (by omega),count_bit,complement,lc]

theorem pair_count (M : Mat) (x y : I) (C : List I) (lc : C.length = 11) :
    pc (miss M C x ||| miss M C y) + meet M C x y = 11 := by
  rw [pc,miss,miss,Nine.or_digits11,pop_map _ _ (by omega),← filter_row,count_bit,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j)) = (fun j => !(M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem triple_count (M : Mat) (x y z : I) (C : List I) (lc : C.length = 11) :
    pc (miss M C x ||| miss M C y ||| miss M C z) +
      meet M (C.filter (M x)) y z = 11 := by
  rw [pc,miss,miss,miss,Nine.or_digits11,Nine.or_digits11,pop_map _ _ (by omega),
    ← filter_row,count_bit,List.filter_filter,List.filter_filter]
  have e : (fun j => !(M x j) || !(M y j) || !(M z j)) =
      (fun j => !(M z j && M y j && M x j)) := by
    funext j
    cases M x j <;> cases M y j <;> cases M z j <;> rfl
  rw [e,EncodeTail.complement,lc]

theorem transfer_sum (M : Mat) (R C : List I) (lc : C.length = 11) :
    cost (encode M R C) + total R (row M C) = 11 * R.length := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    change pc (miss M C i) + cost (encode M R C) + total (i :: R) _ = _
    rw [tot_cons,List.length_cons]
    have e := pop_zeros11 M C lc i
    omega


structure Pivot (M : Mat) (a : I) (R C : List I) : Prop where
  reg : Regular M 12 13
  pr : R.Perm (Nine.rest a)
  nc : C.Nodup
  lc : C.length = 11
  occ : ∀ j ∈ C, M a j = true
  heavy : 94 ≤ total R (row M C)

variable {M : Mat} {a : I} {R C : List I}

theorem Pivot.nr (h : Pivot M a R C) : R.Nodup :=
  h.pr.symm.nodup (nodupAll.erase _)

theorem Pivot.lr (h : Pivot M a R C) : R.length = 14 :=
  h.pr.length_eq.trans (lenErase a)

theorem Pivot.ne (h : Pivot M a R C) {i : I} (hi : i ∈ R) : i ≠ a :=
  (nodupAll.mem_erase_iff.mp (h.pr.mem_iff.mp hi)).1

theorem Pivot.cover (h : Pivot M a R C) (x : I) :
    C.filter (M x) ⊆ common M a x := by
  intro j hj
  obtain ⟨c,m⟩ := List.mem_filter.mp hj
  exact List.mem_filter.mpr ⟨memAll j,(Bool.and_eq_true _ _).mpr ⟨h.occ j c,m⟩⟩

theorem Pivot.sub (h : Pivot M a R C) (x y : I) :
    (C.filter (M x)).filter (M y) ⊆ tripleCols M a x y := by
  intro j hj
  obtain ⟨c,m⟩ := List.mem_filter.mp hj
  exact List.mem_filter.mpr ⟨h.cover x c,m⟩

theorem Pivot.nd (h : Pivot M a R C) (x y : I) :
    ((C.filter (M x)).filter (M y)).Nodup :=
  List.filter_sublist.nodup (List.filter_sublist.nodup h.nc)

theorem Pivot.wt (h : Pivot M a R C) (i : I) (hi : i ∈ R) :
    5 ≤ row M C i ∧ row M C i ≤ 10 := by
  constructor
  · have lo := h.reg.2.1.1 i
    have lc := h.lc
    have la : allLines.length = 15 := List.length_finRange
    rw [count_bit] at lo ⊢
    have sub : (C.filter fun j => !(M i j)) ⊆ (allLines.filter fun j => !(M i j)) := by
      intro j hj
      exact List.mem_filter.mpr ⟨memAll _,(List.mem_filter.mp hj).2⟩
    have b := (List.filter_sublist.nodup h.nc).length_le_of_subset sub
    have t := EncodeTail.complement C (M i)
    have u := EncodeTail.complement allLines (M i)
    have small : (allLines.filter fun j => !(M i j)).length ≤ 6 := by
      rw [la] at u
      apply Nat.le_of_add_le_add_right (b:=(allLines.filter (M i)).length)
      rw [u]; omega
    have c := Nat.le_trans b small
    rw [lc] at t
    apply Nat.le_of_add_le_add_left (a:=(C.filter fun j => !(M i j)).length)
    rw [t]; omega
  · rw [count_bit]
    exact Nat.le_trans ((List.filter_sublist.nodup h.nc).length_le_of_subset (h.cover i))
      (pair_at_most_ten M h.reg.1.1 h.reg.2.1.2 a i (h.ne hi).symm)

theorem Pivot.col_eq (h : Pivot M a R C) (j : Nat) (hj : j < C.length) :
    holes (encode M R C) j + col M allLines C[j] = 15 := by
  have e := Nine.holes_encode M C _ R h.pr j hj
  rw [show (Nine.rest a).length = 14 from lenErase a] at e
  rw [Nine.inside_incidence M a C[j] (List.mem_filter.mpr
    ⟨memAll _,h.occ _ (List.getElem_mem hj)⟩)]
  omega

theorem Pivot.pair_bound (h : Pivot M a R C) {x y : I} (hx : x ∈ R)
    (hy : y ∈ R) (xy : x ≠ y) :
    meet M C x y ≤ (tripleCols M a x y).length ∧ (tripleCols M a x y).length ≤ 6 := by
  refine ⟨?_,triple_at_most_six M h.reg.1.1 h.reg.2.1.2 a x y
    (h.ne hx).symm (h.ne hy) xy.symm⟩
  rw [← filter_row,count_bit]
  exact (h.nd x y).length_le_of_subset (h.sub x y)

theorem Pivot.triple_bound (h : Pivot M a R C) {x y z : I} (hx : x ∈ R)
    (hy : y ∈ R) (hz : z ∈ R) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    meet M (C.filter (M x)) y z ≤ 3 := by
  have bound := h.reg.1.1 a x y z (h.ne hx).symm
    (h.ne hy) xy.symm (h.ne hz) xz.symm yz
  rw [← filter_row,count_bit] at bound ⊢
  apply Nat.le_trans _ bound
  apply (List.filter_sublist.nodup (h.nd x y)).length_le_of_subset
  intro k hk
  obtain ⟨c,m⟩ := List.mem_filter.mp hk
  exact List.mem_filter.mpr ⟨h.sub x y c,m⟩

theorem Pivot.saturated (h : Pivot M a R C) {x y : I} (hx : x ∈ R) (hy : y ∈ R)
    (xy : x ≠ y) (six : pc (miss M C x ||| miss M C y) = 5) :
    (∀ z ∈ R, x ≠ z → y ≠ z → pc (miss M C x ||| miss M C y ||| miss M C z) = 8) ∧
      (∀ j : Nat, j < 11 → (miss M C x ||| miss M C y).testBit j = false →
        holes (encode M R C) j = 6) := by
  have cnt := pair_count M x y C h.lc
  obtain ⟨lo,hi⟩ := h.pair_bound hx hy xy
  have eq6 : (tripleCols M a x y).length = 6 := by omega
  obtain ⟨rows,cols⟩ := triple_equality M h.reg.1.1 h.reg.2.1.2 a x y
    (h.ne hx).symm (h.ne hy) xy.symm eq6
  constructor
  · intro z hz xz yz
    have zm : z ∈ (others a x).erase y :=
      (nodupOthers a x).mem_erase_iff.mpr ⟨yz.symm,(nodupAll.erase a).mem_erase_iff.mpr
        ⟨xz.symm,h.pr.mem_iff.mp hz⟩⟩
    have rev : tripleCols M a x y ⊆ (C.filter (M x)).filter (M y) := by
      intro j hj
      apply Classical.byContradiction
      intro nh
      have nd := List.nodup_cons.mpr ⟨nh,h.nd x y⟩
      have le := nd.length_le_of_subset (List.cons_subset.mpr ⟨hj,h.sub x y⟩)
      rw [List.length_cons] at le
      rw [← filter_row,count_bit] at cnt
      omega
    have rw3 := rows z zm
    rw [count_bit] at rw3
    have sub : (tripleCols M a x y).filter (M z) ⊆
        ((C.filter (M x)).filter (M y)).filter (M z) := by
      intro j hj
      obtain ⟨c,m⟩ := List.mem_filter.mp hj
      exact List.mem_filter.mpr ⟨rev c,m⟩
    have nd : (tripleCols M a x y).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
    have le := (List.filter_sublist.nodup nd).length_le_of_subset sub
    have bound := h.triple_bound hx hy hz xy xz yz
    have triple := triple_count M x y z C h.lc
    rw [← filter_row,count_bit] at bound triple
    omega
  · intro j hj e
    have jl : j < C.length := by rw [h.lc];exact hj
    rw [Nat.testBit_or,miss,miss,get_digit _ j (by simpa),get_digit _ j (by simpa),
      List.getElem_map,List.getElem_map] at e
    simp at e
    have js : C[j] ∈ (C.filter (M x)).filter (M y) := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨List.getElem_mem jl,e.1⟩,e.2⟩
    have co := cols C[j] (h.sub x y js)
    have h15 := h.col_eq j jl
    omega

theorem transfer_pair (h : Pivot M a R C) (x y : Nat)
    (sub : [x,y].Sublist (encode M R C)) :
    5 ≤ pc (x ||| y) ∧ (pc (x ||| y) = 5 →
      ∀ j : Nat, j < 11 → (x ||| y).testBit j = false → holes (encode M R C) j = 6) := by
  change [x,y].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain rfl := List.map_eq_nil_iff.mp eu
  have nd := hs.nodup h.nr
  have neq : i ≠ j := fun q => (List.nodup_cons.mp nd).1 (by simp [q])
  have hi : i ∈ R := hs.subset (by simp)
  have hj : j ∈ R := hs.subset (by simp)
  have b := h.pair_bound hi hj neq
  have cnt := pair_count M i j C h.lc
  exact ⟨by omega,fun six => (h.saturated hi hj neq six).2⟩

theorem transfer_triple (h : Pivot M a R C) (x y z : Nat)
    (sub : [x,y,z].Sublist (encode M R C)) :
    8 ≤ pc (x ||| y ||| z) ∧
    ((pc (x ||| y) = 5 ∨ pc (x ||| z) = 5 ∨ pc (y ||| z) = 5) → pc (x ||| y ||| z) = 8) := by
  change [x,y,z].Sublist (R.map (miss M C)) at sub
  obtain ⟨S,hs,e⟩ := List.sublist_map_iff.mp sub
  obtain ⟨i,T,rfl,rfl,et⟩ := List.map_eq_cons_iff.mp e.symm
  obtain ⟨j,U,rfl,rfl,eu⟩ := List.map_eq_cons_iff.mp et
  obtain ⟨l,V,rfl,rfl,ev⟩ := List.map_eq_cons_iff.mp eu
  obtain rfl := List.map_eq_nil_iff.mp ev
  have nd := hs.nodup h.nr
  have ni := (List.nodup_cons.mp nd).1
  have nj := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have ij : i ≠ j := fun q => ni (by simp [q])
  have il : i ≠ l := fun q => ni (by simp [q])
  have jl : j ≠ l := fun q => nj (by simp [q])
  have hi : i ∈ R := hs.subset (by simp)
  have hj : j ∈ R := hs.subset (by simp)
  have hl : l ∈ R := hs.subset (by simp)
  have b := h.triple_bound hi hj hl ij il jl
  have cnt := triple_count M i j l C h.lc
  refine ⟨by omega,?_⟩
  rintro (e|e|e)
  · exact (h.saturated hi hj ij e).1 l hl il jl
  · rw [Nat.or_assoc,Nat.or_comm (miss M C j),← Nat.or_assoc]
    exact (h.saturated hi hl il e).1 j hj ij jl.symm
  · rw [Nat.or_assoc,Nat.or_comm (miss M C i)]
    exact (h.saturated hj hl jl e).1 i hi ij.symm il.symm

theorem valid_of_pivot (h : Pivot M a R C) : Valid (encode M R C) := by
  refine ⟨by rw [encode,List.length_map,h.lr],?_,?_,fun x y s => (transfer_pair h x y s).1,
    fun x y z s => (transfer_triple h x y z s).1,?_,?_⟩
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have b := Digits.bound (C.map fun j => !(M i j))
    rw [List.length_map,h.lc] at b
    exact b
  · intro m hm
    change m ∈ R.map (miss M C) at hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have bounds := h.wt _ hi
    have weight := pop_zeros11 M C h.lc i
    omega
  · have e := transfer_sum M R C h.lc
    have floor := h.heavy
    rw [h.lr] at e
    omega
  · intro j hj
    have lt : j < C.length := by rw [h.lc];exact hj
    have e := h.col_eq j lt
    have lo := h.reg.2.1.2 C[j]
    have hi := h.reg.2.2.2.2 C[j]
    omega

theorem Pivot.perm {U V : List I} (h : Pivot M a R C)
    (pr : U.Perm R) (pc' : V.Perm C) : Pivot M a U V := by
  have wt (i : I) : row M V i = row M C i := (pc'.map (bit M i)).sum_nat
  refine ⟨h.reg,pr.trans h.pr,pc'.symm.nodup h.nc,pc'.length_eq.trans h.lc,
    fun j hj => h.occ _ (pc'.mem_iff.mp hj),?_⟩
  rw [congr_total (g:=row M C) (fun i _ => wt i)]
  exact Nat.le_trans h.heavy (Nat.le_of_eq (pr.map _).sum_nat.symm)

theorem normalize (p : Pivot M a R C) :
    ∃ U V : List I, U.Perm R ∧ V.Perm C ∧ Pivot M a U V ∧
      Valid (encode M U V) ∧ Optimal (encode M U V) ∧ Sorted (encode M U V) := by
  let F := fun W : List Nat => ∃ U V : List I, U.Perm R ∧ V.Perm C ∧ encode M U V = W
  have step : ∃ W, F W ∧ W.length = 14 :=
    ⟨_,⟨R,C,.refl _,.refl _,rfl⟩, by rw [encode,List.length_map,p.lr]⟩
  obtain ⟨W,⟨U,V,pr,pv,rfl⟩,lw,mn⟩ := choose_list_min 14 F step
  have b := p.perm pr pv
  have val := valid_of_pivot b
  have o : Optimal (encode M U V) := by
    intro X Q px pq
    obtain ⟨R',C',pr',pc',e⟩ := rotate_encode M U V X Q b.lc px pq
    exact mn _ ⟨R',C',pr'.trans pr,pc'.trans pv,e⟩ (by rw [List.length_map,px.length_eq,lw])
  exact ⟨U,V,pr,pv,b,val,o,o.sorted val.bd⟩


theorem select (h : Regular M 12 13) {a : I} (C : List I) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (t : 94 ≤ total (rest a) (row M C)) :
    ∃ U V : List I, U.Perm (rest a) ∧ V.Perm C ∧ Valid (encode M U V) ∧
      Optimal (encode M U V) ∧ Sorted (encode M U V) := by
  have p : Pivot M a (rest a) C := ⟨h,.refl _,nc,lc,occ,t⟩
  obtain ⟨U,V,pr,pv,_,v,o,s⟩ := normalize p
  exact ⟨U,V,pr,pv,v,o,s⟩

end Nine.Wide
#print axioms Nine.Wide.select
#print axioms Nine.Wide.transfer_triple
