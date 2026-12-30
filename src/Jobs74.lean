module
public import Combined74
@[expose] public section

/-! The remaining 24 entries describe actual fourth-level tasks. They
can be used as a complete index in the next stage, without guessing a
pool for any of the prefixes. -/
namespace Phase74
open Phase72 Review72 Phase73 Review73 Scope73

theorem parent74 {x y : Node} (hx : x ∈ frontier 11 3 root) (hy : y ∈ children 10 x) :
    y.rows.take 3 = x.rows := by
  have mem : x.rows ∈ firstThree := first_three ▸ List.mem_map_of_mem hx
  have sz : x.rows.length = 3 := (by decide : ∀ p ∈ firstThree, p.length = 3) x.rows mem
  unfold children at hy
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hy
  exact List.take_left' sz

theorem reached19 (v : List Nat) (hv : v ∈ fromOthers) (he : v.take 3 = [3,12,19]) :
    ∃ x ∈ frontier 11 3 root, x.rows = [3,12,19] ∧
        ∃ y ∈ children 10 x, y.rows = v ∧ Blocked 10 y := by
  simp only [fromOthers,keep72,fourthRows,List.mem_filter,List.mem_map,List.mem_flatMap] at hv
  obtain ⟨⟨⟨y,⟨x,⟨hx,_⟩,hy⟩,rfl⟩,_⟩,_⟩ := hv
  have eq := (parent74 hx hy).symm.trans he
  exact ⟨x,hx,eq,y,hy,rfl,all19_children x hx eq y hy⟩

theorem remaining_reached (p : List Nat) (hp : p ∈ leftRows74) :
    ∃ x ∈ frontier 11 3 root, x.rows ∈ threeLeft ∧
      ∃ y ∈ children 10 x, y.rows = p ∧ y.rows ∉ cuts4 := by
  have mem := tally74.2.2.2.2.2 p hp
  simp only [leftRows74,fromOthers,keep72,fourthRows,List.mem_filter,List.mem_map,
    List.mem_flatMap] at hp
  obtain ⟨⟨⟨⟨y,⟨x,⟨hx,_⟩,hy⟩,rfl⟩,nok⟩,_⟩,_⟩ := hp
  rw [parent74 hx hy] at mem
  exact ⟨x,hx,mem,y,hy,rfl,by simpa using nok⟩

def Jobs24 : Prop :=
  ∀ p ∈ leftRows74, ∀ x ∈ frontier 11 3 root, ∀ y ∈ children 10 x,
    y.rows = p → Blocked 10 y

theorem jobs24_iff : Remaining74 ↔ Jobs24 := by
  constructor
  · intro goal p hp x hx y hy eq
    subst p
    have mem := tally74.2.2.2.2.2 _ hp
    rw [parent74 hx hy] at mem
    simp only [leftRows74,fromOthers,keep72,List.mem_filter] at hp
    exact goal x hx mem y hy (by simpa using hp.1.1.2)
  · intro goal x hx xx y hy ny
    have facts := (by decide : ∀ v ∈ threeLeft,
      v ∈ five ∧ v ≠ [3,5,25] ∧ v ≠ [3,12,19]) x.rows xx
    apply goal y.rows _ x hx y hy rfl
    have h4 : y.rows ∈ fourthRows := by
      unfold fourthRows
      exact List.mem_map_of_mem (List.mem_flatMap.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr facts.1⟩,hy⟩)
    simp [leftRows74,fromOthers,keep72,h4,ny,parent74 hx hy,facts.2.1,facts.2.2]

theorem original_iff_24 : PreviousJobs ↔ Jobs24 :=
  Phase74.previous_iff_three.trans jobs24_iff

end Phase74
#print axioms Phase74.original_iff_24
#print axioms Phase74.remaining_reached
#print axioms Phase74.reached19
