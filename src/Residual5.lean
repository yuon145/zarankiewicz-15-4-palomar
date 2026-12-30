module
public import Boundary75
public import Residual14
public import Close24
@[expose] public section


namespace Phase75
open Phase72 Phase73 Phase74 Review72 Review73 Scope73 Review74

def left5 := left14.filter fun p => p.take 3 != [3,5,24]
def Jobs5 : Prop :=
  ∀ p ∈ left5, ∀ x ∈ frontier 11 3 root, ∀ y ∈ children 10 x,
    y.rows = p → Blocked 10 y

theorem jobs5_iff : Jobs14 ↔ Jobs5 := by
  constructor
  · exact fun jobs p hp => jobs p (List.mem_filter.mp hp).1
  · intro jobs p hp x hx y hy eq
    by_cases he : p.take 3 = [3,5,24]
    · rw [← eq,parent74 hx hy] at he
      exact children24 x hx he y hy
    · exact jobs p (List.mem_filter.mpr ⟨hp, by simpa using he⟩) x hx y hy eq

theorem previous_iff_5 : PreviousJobs ↔ Jobs5 := previous_iff_14.trans jobs5_iff

theorem residual5_data : left5 =
    [[3,12,48,21],[3,12,48,67],[3,12,48,69],[3,12,48,192],[3,12,48,193]] := by
  unfold left5
  rw [residual14_data]; decide +kernel

theorem count5 : left5.Nodup ∧ left5.length = 5 ∧
    (left14.filter (fun r => r.take 3 == [3,5,24])).length = 9 := by
  rw [residual5_data,residual14_data]; decide +kernel

theorem reached5 (p : List Nat) (hp : p ∈ left5) :
    ∃ x ∈ frontier 11 3 root, x.rows = [3,12,48] ∧
       ∃ y ∈ children 10 x, y.rows = p ∧ y.rows ∉ cuts4 := by
  obtain ⟨m,ne⟩ := List.mem_filter.mp hp
  obtain ⟨x,hx,xx,y,hy,eq,c⟩ := reached14 p m
  refine ⟨x,hx,?_,y,hy,eq,c⟩
  rw [← eq,parent74 hx hy] at ne
  exact (by decide : ∀ v ∈ [[3,5,24],[3,12,48]],
      (v != [3,5,24]) = true → v = [3,12,48]) _ xx ne

end Phase75
#print Phase75.Jobs5
#check @Phase75.previous_iff_5
#print axioms Phase75.previous_iff_5
#print axioms Phase75.count5
#print axioms Phase75.reached5
