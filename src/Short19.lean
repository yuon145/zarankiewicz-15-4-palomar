module
public import Short19Block00
public import Short19Block01
public import Short19Block02
public import Short19Block03
public import Short19Block04
public import Short19Block05
public import Short19Block06
public import Short19Block07
public import Short19Block08
public import Short19Block09
public import Short19Block10
public import Short19Block11
public import Short19Block12
public import Short19Block13
public import Short19Block14
public import Short19Block15
@[expose] public section

namespace Phase74
open Phase72 Review72
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def blocks : List (List (List Nat × ShortCert)) := [block00,block01,block02,block03,block04,block05,block06,block07,block08,block09,block10,block11,block12,block13,block14,block15]

theorem blocks_all : ∀ b ∈ blocks, shortBlock b = true := by
  intro b hb
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem blocks_cover : blocks.flatMap (fun b => b.map Prod.fst) = live444 := by
  rfl

theorem short19_sound (U : List Nat) (hu : U ∈ live444) (opt : Optimal U) (tr : Triple U) :
    U ∈ listed19 := by
  rw [← blocks_cover,List.mem_flatMap] at hu
  obtain ⟨b,hb,mem⟩ := hu
  exact shortBlock_sound b (blocks_all b hb) U mem opt tr

theorem length444 : live444.length = 444 := by decide +kernel
theorem length87 : listed19.length = 87 := by decide +kernel
theorem distinct87 : listed19.Nodup := by decide +kernel

end Phase74
#check @Phase74.short19_sound
#print axioms Phase74.short19_sound
