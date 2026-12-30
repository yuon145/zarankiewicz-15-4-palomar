module
public import HCanon
public import HInside
@[expose] public section


/-!
Select one pivot line in the orientation in which the actual maximum is
attained. With maximum 14 delete the missing column. With maximum 15
delete a column of degree at most 9, guaranteed by the total mass.
The resulting 14 × 14 rectangle has at least 118 entries equal to one.
-/
namespace High
open Z15 Deletion

variable {M : Mat}

/-- Orient the actual maximum as a row even when only a column attains it. -/
theorem orient {d : Nat} (h : Regular M 14 15) (ge : 1 ≤ d)
    (top : ¬ Cap M (d-1)) (cap : Cap M d) :
    ∃ N a, Regular N 14 15 ∧ Cap N d ∧ row N allLines a = d := by
  apply Classical.byContradiction
  intro bad
  apply top
  constructor
  · intro i
    have ne : row M allLines i ≠ d := fun e => bad ⟨M,i,h,cap,e⟩
    have := cap.1 i
    omega
  · intro j
    have ht : Regular (transpose M) 14 15 := by
      refine ⟨⟨safe_transpose M h.1.1,(count_transpose M).trans h.1.2⟩,
        ⟨h.2.1.2,h.2.1.1⟩,?_,⟨h.2.2.2.2,h.2.2.2.1⟩⟩
      exact fun e => h.2.2.1 ⟨e.2,e.1⟩
    have ne : col M allLines j ≠ d := fun e =>
      bad ⟨transpose M,j,ht,⟨cap.2,cap.1⟩,e⟩
    have := cap.2 j
    omega

theorem select_pivot (h : Regular M 14 15) :
    ∃ N a j, Regular N 14 15 ∧
      (∀ i ∈ allLines.erase j, N a i = true) ∧
      row N allLines a + col N allLines j ≤ 28 := by
  by_cases top : Cap M 14
  · obtain ⟨N,a,reg,cap,e⟩ := orient h (by decide : 1 ≤ 14) h.2.2.1 top
    have zero : ∃ j, N a j = false := by
      apply Classical.byContradiction
      intro bad
      have eq : allLines.filter (N a) = allLines := List.filter_eq_self.mpr
        (fun i _ => by cases hi : N a i with | true => rfl | false => exact False.elim (bad ⟨i,hi⟩))
      rw [count_bit,eq,show allLines.length = 15 from List.length_finRange] at e
      contradiction
    obtain ⟨j,hj⟩ := zero
    refine ⟨N,a,j,reg,?_,by have := cap.2 j; omega⟩
    have full : row N (allLines.erase j) a = 14 := by
      unfold row at e ⊢
      rw [peel (memAll j),show bit N a j = 0 by simp [bit,hj]] at e
      simpa only [Nat.zero_add] using e
    rw [count_bit] at full
    exact List.length_filter_eq_length_iff.mp (full.trans (lenErase j).symm)
  · obtain ⟨N,a,reg,_,e⟩ := orient h (by decide : 1 ≤ 15) top (cap15 M)
    have low : ∃ j, col N allLines j ≤ 9 := by
      apply Classical.byContradiction
      intro no
      have bound := upper (s := allLines) (f := fun _ => 10) (g := col N allLines)
        (fun j _ => Nat.le_of_not_gt (fun lt => no ⟨j,by omega⟩))
      rw [tot_const,show allLines.length = 15 from List.length_finRange,← mass] at bound
      change 15*10 ≤ weight N at bound
      rw [reg.1.2] at bound
      omega
    obtain ⟨j,hj⟩ := low
    refine ⟨N,a,j,reg,?_,by omega⟩
    rw [count_bit] at e
    have use := List.length_filter_eq_length_iff.mp
      (e.trans (show allLines.length = 15 from List.length_finRange).symm)
    exact fun i _ => use i (memAll _)

theorem project (h : Regular M 14 15) (a j : I)
    (occ : ∀ c ∈ allLines.erase j, M a c = true)
    (loss : row M allLines a + col M allLines j ≤ 28) :
    Block M (allLines.erase a) (allLines.erase j) := by
  let C := allLines.erase j
  have cover (x : I) : C.filter (M x) ⊆ common M a x := by
    intro k hk
    obtain ⟨c,m⟩ := List.mem_filter.mp hk
    exact List.mem_filter.mpr ⟨memAll k,(Bool.and_eq_true _ _).mpr ⟨occ k c,m⟩⟩
  have sub (x y : I) : (C.filter (M x)).filter (M y) ⊆ tripleCols M a x y := by
    intro k hk
    obtain ⟨c,m⟩ := List.mem_filter.mp hk
    exact List.mem_filter.mpr ⟨cover x c,m⟩
  have nd (x y : I) : ((C.filter (M x)).filter (M y)).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (nodupAll.erase j))
  refine ⟨nodupAll.erase _,nodupAll.erase _,lenErase _,lenErase _,?_,?_,?_,?_⟩
  · intro i _
    have lo := h.2.1.1 i
    have lj := lost (M := transpose M) (memAll j) i
    change row M allLines i ≤ row M (allLines.erase j) i + 1 at lj
    omega
  · intro x hx y hy xy
    have bound := triple_at_most_six M h.1.1 h.2.1.2 a x y
      (Ne.symm (nodupAll.mem_erase_iff.mp hx).1) (nodupAll.mem_erase_iff.mp hy).1 xy.symm
    rw [← filter_row,count_bit]
    exact Nat.le_trans ((nd x y).length_le_of_subset (sub x y)) bound
  · intro x hx y hy z hz xy xz yz
    have bound := h.1.1 a x y z (Ne.symm (nodupAll.mem_erase_iff.mp hx).1)
      (nodupAll.mem_erase_iff.mp hy).1 xy.symm (nodupAll.mem_erase_iff.mp hz).1 xz.symm yz
    rw [← filter_row,count_bit] at bound ⊢
    apply Nat.le_trans _ bound
    apply (List.filter_sublist.nodup (nd x y)).length_le_of_subset
    intro k hk
    obtain ⟨c,m⟩ := List.mem_filter.mp hk
    exact List.mem_filter.mpr ⟨sub x y c,m⟩
  · have w := h.1.2
    unfold weight at w
    rw [peel (memAll a), mass,peel (memAll j)] at w
    have le : col M (allLines.erase a) j ≤ col M allLines j := by
      unfold col
      rw [peel (memAll a)]
      omega
    rw [mass]
    omega

theorem project_high (h : Regular M 14 15) : ∃ N R C, Block N R C := by
  obtain ⟨N,a,j,r,t,k⟩ := select_pivot h
  exact ⟨N,_,_,project r a j t k⟩

theorem Block.perm {R C U V : List I} (h : Block M R C)
    (pr : U.Perm R) (pc' : V.Perm C) : Block M U V := by
  have wt (i : I) : row M V i = row M C i := (pc'.map (bit M i)).sum_nat
  refine ⟨pr.symm.nodup h.nr,pc'.symm.nodup h.nc,pr.length_eq.trans h.lr,
    pc'.length_eq.trans h.lc,?_,?_,?_,?_⟩
  · intro i hi
    rw [wt]
    exact h.wt i (pr.mem_iff.mp hi)
  · intro i hi j hj ij
    apply Nat.le_trans _ (h.pair i (pr.mem_iff.mp hi) j (pr.mem_iff.mp hj) ij)
    exact Nat.le_of_eq ((pc'.map _).sum_nat)
  · intro i hi j hj k hk ij ik jk
    apply Nat.le_trans _ (h.triple i (pr.mem_iff.mp hi) j (pr.mem_iff.mp hj)
      k (pr.mem_iff.mp hk) ij ik jk)
    exact Nat.le_of_eq (((pc'.filter (M i)).map _).sum_nat)
  · rw [congr_total (g:=row M C) (fun i _ => wt i)]
    exact Nat.le_trans h.sum (Nat.le_of_eq (pr.map _).sum_nat.symm)

open EncodeTail

theorem high_select (h : Regular M 14 15) :
    ∃ W, Valid W ∧ Optimal W ∧ Sorted W := by
  obtain ⟨N,R,C,block⟩ := project_high h
  let F := fun W : List Nat => ∃ U V : List I, Block N U V ∧ encode N U V = W
  have step : ∃ W, F W ∧ W.length = 14 :=
    ⟨_,⟨R,C,block,rfl⟩, by rw [encode,List.length_map,block.lr]⟩
  obtain ⟨W,⟨U,V,b,rfl⟩,lw,mn⟩ := choose_list_min 14 F step
  have val := valid_of_block b
  have o : Optimal (encode N U V) := by
    intro X Q pv pq
    obtain ⟨R',C',pr',pc',e⟩ := rotate_encode N U V X Q b.lc pv pq
    exact mn _ ⟨R',C',b.perm pr' pc',e⟩ (by rw [List.length_map,pv.length_eq,lw])
  exact ⟨_,val,o,o.sorted val.bd⟩

end High
#print axioms High.project_high
#print axioms High.high_select
