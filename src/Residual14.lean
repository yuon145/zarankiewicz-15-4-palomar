module
public import Jobs74
public import Close21
@[expose] public section


namespace Review74
open Phase72 Phase73 Phase74 Review72 Review73 Scope73

def left14 := leftRows74.filter fun p => p.take 3 != [3,12,21]
def Jobs14 : Prop :=
  ∀ p ∈ left14, ∀ x ∈ frontier 11 3 root, ∀ y ∈ children 10 x,
    y.rows = p → Blocked 10 y

theorem jobs14_iff : Jobs24 ↔ Jobs14 := by
  constructor
  · exact fun jobs p hp => jobs p (List.mem_filter.mp hp).1
  · intro jobs p hp x hx y hy eq
    by_cases he : p.take 3 = [3,12,21]
    · rw [← eq,parent74 hx hy] at he
      exact children21 x hx he y hy
    · exact jobs p (List.mem_filter.mpr ⟨hp, by simpa using he⟩) x hx y hy eq

theorem previous_iff_14 : PreviousJobs ↔ Jobs14 :=
  Phase74.original_iff_24.trans jobs14_iff

theorem residual14_data : left14 =
    [[3,5,24,40],[3,5,24,41],[3,5,24,42],[3,5,24,56],[3,5,24,96],
     [3,5,24,97],[3,5,24,98],[3,5,24,104],[3,5,24,224],
     [3,12,48,21],[3,12,48,67],[3,12,48,69],[3,12,48,192],[3,12,48,193]] := by
  unfold left14 leftRows74
  rw [residual_eq.1]
  decide +kernel

theorem count14 : left14.Nodup ∧ left14.length = 14 ∧
    (left14.filter (fun r => r.take 3 == [3,5,24])).length = 9 ∧
    (left14.filter (fun r => r.take 3 == [3,12,48])).length = 5 := by
  rw [residual14_data]; decide +kernel

theorem reached14 (p : List Nat) (hp : p ∈ left14) :
    ∃ x ∈ frontier 11 3 root, x.rows ∈ [[3,5,24],[3,12,48]] ∧
       ∃ y ∈ children 10 x, y.rows = p ∧ y.rows ∉ cuts4 := by
  obtain ⟨m,ne⟩ := List.mem_filter.mp hp
  obtain ⟨x,hx,xx,y,hy,eq,c⟩ := remaining_reached p m
  refine ⟨x,hx,?_,y,hy,eq,c⟩
  rw [← eq,parent74 hx hy] at ne
  exact (by decide : ∀ v ∈ threeLeft, (v != [3,12,21]) = true →
     v ∈ [[3,5,24],[3,12,48]]) _ xx ne

end Review74
#print Review74.Jobs14
#check @Review74.previous_iff_14
#print axioms Review74.previous_iff_14
#print axioms Review74.count14
#print axioms Review74.reached14
