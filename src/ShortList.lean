module
public import LiveList
public import Short00
public import Short01
public import Short02
public import Short03
public import Short04
public import Short05
public import Short06
public import Short07
public import Short08
public import Short09
public import Short10
public import Short11
public import Short12
public import Short13
public import Short14
public import Short15
public import Short16
public import Short17
public import Short18
@[expose] public section

namespace Review73
open Phase72 Review72
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def blocks : List (List (List Nat × ShortCert)) := [block00,block01,block02,block03,block04,block05,block06,block07,block08,block09,block10,block11,block12,block13,block14,block15,block16,block17,block18]

theorem blocks_all : ∀ b ∈ blocks, shortBlock b = true := by
  intro b hb
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact close00
  · exact close01
  · exact close02
  · exact close03
  · exact close04
  · exact close05
  · exact close06
  · exact close07
  · exact close08
  · exact close09
  · exact close10
  · exact close11
  · exact close12
  · exact close13
  · exact close14
  · exact close15
  · exact close16
  · exact close17
  · exact close18

theorem blocks_cover : blocks.flatMap (fun b => b.map Prod.fst) = live1216 := by
  rfl

theorem shortlist (U : List Nat) (h : U ∈ live1216) (opt : Optimal U) (tr : Triple U) :
    U ∈ listed := by
  rw [← blocks_cover,List.mem_flatMap] at h
  obtain ⟨b,hb,hu⟩ := h
  exact shortBlock_sound b (blocks_all b hb) U hu opt tr

end Review73
#print axioms Review73.shortlist
