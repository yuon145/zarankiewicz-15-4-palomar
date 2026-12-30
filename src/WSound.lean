module
public import WOuter11
@[expose] public section


/- The concrete certificate is untrusted. An index is the actual 14-bit
support, and each discarded bit must give a forbidden intersection. -/
namespace Nine.Wide
open Z15 Deletion EncodeTail
variable {x z t : Nat} {C : List Nat}

theorem pop_subset {u v : Nat} (s : v &&& u = u) : ClearBits.pop u ≤ ClearBits.pop v := by
  unfold ClearBits.pop
  apply (List.filter_sublist.nodup (List.nodup_range (n:=14))).length_le_of_subset
  intro i hi
  obtain ⟨m,q⟩ := List.mem_filter.mp hi
  have p := congrArg (fun a => Nat.testBit a i) s
  rw [Nat.testBit_and,q,Bool.and_true] at p
  exact List.mem_filter.mpr ⟨m,p⟩

theorem hit_no {u q n : Nat} (b : q < 16384)
    (big : (ClearBits.repeatClear n q == 0) = false)
    (sub : u &&& q = q) (bound : x < 16384)
    (has : (supers q).testBit x = true) (cap : ClearBits.pop (x &&& u) ≤ n) : False := by
  have eq := (super_bit _ _ b bound).mp has
  have le : ClearBits.pop q ≤ n := Nat.le_trans (pop_subset (v:=x &&& u) (by
    rw [Nat.and_assoc,sub,eq])) cap
  have pass := (ClearBits.threshold 14 n q b).mpr le
  exact Bool.noConfusion ((beq_iff_eq.mpr pass).symm.trans big)

theorem miss3 (ct : test3 C t = true) (safe : Inner x C) (bound : x < 16384)
    (has : (supers (qset t)).testBit x = true) : False := by
  simp only [test3,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at ct
  obtain ⟨⟨⟨⟨⟨ij,jk⟩,kc⟩,b⟩,large⟩,sub⟩ := ct
  exact hit_no b large sub bound has (safe _ _ _ ij jk kc)

theorem miss2 (ct : test2 C t = true) (safe : PairSafe z C) (bound : z < 16384)
    (has : (supers (qset t)).testBit z = true) : False := by
  simp only [test2,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at ct
  obtain ⟨⟨⟨⟨ij,jc⟩,b⟩,large⟩,sub⟩ := ct
  exact hit_no b large sub bound has (safe _ _ ij jc)

theorem p8_bit (b : x < 16384) (lo : 8 ≤ ClearBits.pop x) (hi : ClearBits.pop x ≤ 12) :
    p8.testBit x = true := by
  simp only [p8,Nat.testBit_or,Bool.or_eq_true,pool_bit,b,true_and]
  omega

theorem p7_bit (b : z < 16384) (lo : 7 ≤ ClearBits.pop z) : p7.testBit z = true := by
  have hi : ClearBits.pop z ≤ 14 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  simp only [p7,p8,Nat.testBit_or,Bool.or_eq_true,pool_bit,b,true_and]
  omega

theorem possible {p : Cert} {k : Nat}
    (c : p.cuts.all (test3 C) = true)
    (m : p8 &&& (ban p.cuts ||| (1 <<< p.allow)) = p8)
    (e : extra k p.allow C p.pairs = true)
    (b : x < 16384) (lo : 8 ≤ ClearBits.pop x) (hi : ClearBits.pop x ≤ 12)
    (s : Inner x C) :
    k = 60 ∧ ClearBits.pop x = 8 ∧
    ∀ z, z < 16384 → 7 ≤ ClearBits.pop z → PairSafe z (x::C) → False := by
  have f := congrArg (fun v => Nat.testBit v x) m
  simp only [Nat.testBit_and,p8_bit b lo hi,Bool.true_and,Nat.testBit_or,
    Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at f
  rcases f with banx|same
  · obtain ⟨t,h,u⟩ := (combine_bit _ _ _).mp banx
    exact False.elim (miss3 (List.all_eq_true.mp c t h) s b u)
  have eq : p.allow = x := by omega
  rw [eq] at e
  have ne : x ≠ 0 := by
    intro h
    rw [h] at lo
    exact (by decide : ¬ 8 ≤ ClearBits.pop 0) lo
  simp only [extra,ite_eq_right ne,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨ke,pc⟩,ts⟩,mask⟩ := e
  refine ⟨ke,pc,?_⟩
  intro z bz lz sz
  have w := congrArg (fun v => Nat.testBit v z) mask
  simp only [Nat.testBit_and,p7_bit bz lz,Bool.true_and] at w
  obtain ⟨t,h,u⟩ := (combine_bit _ _ _).mp w
  exact miss2 (List.all_eq_true.mp ts t h) sz bz u

theorem reject {M : Mat} {a : I} {R C : List I}
    (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true)
    (p : Cert) (ok : testsOne (encode M R C) p = true) : False := by
  simp only [testsOne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨wt,c⟩,m⟩,e⟩,wts⟩,plans⟩ := ok
  have lo : 11 ≤ row M allLines a := by
    rw [count_bit,← lc]
    exact nc.length_le_of_subset (fun j hj => List.mem_filter.mpr ⟨memAll j,occ j hj⟩)
  by_cases ha : row M allLines a = 11
  · obtain ⟨X,b,mem,g⟩ := outer11 h pr nc lc occ ha wt
    rw [← wts] at mem
    obtain ⟨⟨w,u⟩,inlist,eq⟩ := List.mem_map.mp mem
    exact tested_no g b eq.symm (List.all_eq_true.mp plans _ inlist)
  have ha' : 12 ≤ row M allLines a := by omega
  obtain ⟨x,b,l,u,s⟩ := outer_any h pr nc lc occ ha'
  have k := (possible (p:=p) c m e b l u s).1
  obtain ⟨y,by',ly,uy,sy,pair⟩ := outer12 h pr nc lc occ ha' k
  obtain ⟨_,py,none⟩ := possible (p:=p) c m e by' ly uy sy
  obtain ⟨z,bz,lz,sz⟩ := pair py
  exact none z bz lz sz
end Nine.Wide
#print axioms Nine.Wide.reject
