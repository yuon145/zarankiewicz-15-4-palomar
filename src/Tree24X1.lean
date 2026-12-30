module
public import Words24
public import Walk24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option pp.maxSteps 300

def poolX1 : List Nat := [73,74,76,81,82,84,97,98,100]

theorem domainX1 : sideDomain24 [3,5,24,40] poolX1 (fun m => pc 8 m = 3 ∧ m < 128) := by
  intro U tr bd w m hm
  have test : ∀ x : Fin 256, pc 8 x.val = 3 → x.val < 128 →
      5 ≤ pc 8 (3 ||| 5 ||| x.val) →
      5 ≤ pc 8 (3 ||| 24 ||| x.val) →
      5 ≤ pc 8 (3 ||| 40 ||| x.val) →
      5 ≤ pc 8 (5 ||| 24 ||| x.val) →
      5 ≤ pc 8 (5 ||| 40 ||| x.val) →
      5 ≤ pc 8 (24 ||| 40 ||| x.val) →
      x.val ∈ poolX1 := by decide +kernel
  have q := List.singleton_sublist.mpr hm
  exact test ⟨m,bd m hm⟩ (w m hm).1 (w m hm).2
    (tr 3 5 m ((by decide : [3,5].Sublist [3,5,24,40]).append q))
    (tr 3 24 m ((by decide : [3,24].Sublist [3,5,24,40]).append q))
    (tr 3 40 m ((by decide : [3,40].Sublist [3,5,24,40]).append q))
    (tr 5 24 m ((by decide : [5,24].Sublist [3,5,24,40]).append q))
    (tr 5 40 m ((by decide : [5,40].Sublist [3,5,24,40]).append q))
    (tr 24 40 m ((by decide : [24,40].Sublist [3,5,24,40]).append q))

def treeX1 : Walk24 := .next [(73,.next [(82,.next [(84,.next [(98,.next [(100,.next [])]),
   (100,.cut [5,3,24,40,73,84,82,100] [0,2,1,3,4,5,6,7])]),
   (98,.cut [24,40,3,5,73,82,98] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.cut [5,3,24,40,73,84] [0,2,1,3,4,5,6,7]),
   (98,.cut [3,5,40,24,73,98] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,73,100] [0,1,2,3,5,4,6,7])]),
   (74,.next [(76,.next [(81,.next [(97,.next [])]),
   (97,.cut [3,5,40,24,74,76,97] [0,1,2,3,5,4,6,7])]),
   (81,.next [(97,.cut [24,40,3,5,81,97,74] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.next [(97,.cut [3,5,40,24,74,97,84] [0,1,2,3,5,4,6,7]),
   (100,.next [])]),
   (97,.cut [3,5,40,24,74,97] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,74,100] [0,1,2,3,5,4,6,7])]),
   (76,.cut [5,3,24,40,76] [0,2,1,3,4,5,6,7]),
   (81,.cut [24,40,3,5,81] [3,4,5,0,1,2,6,7]),
   (82,.next [(84,.next [(97,.cut [3,5,40,24,97,82,84] [0,1,2,3,5,4,6,7]),
   (98,.next [(100,.next [])]),
   (100,.cut [5,3,24,40,84,82,100] [0,2,1,3,4,5,6,7])]),
   (97,.cut [3,5,40,24,97,82] [0,1,2,3,5,4,6,7]),
   (98,.cut [24,40,3,5,82,98] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.cut [5,3,24,40,84] [0,2,1,3,4,5,6,7]),
   (97,.cut [3,5,40,24,97] [0,1,2,3,5,4,6,7]),
   (98,.cut [3,5,40,24,98] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,100] [0,1,2,3,5,4,6,7])]

theorem validateX1 : walkValid24 true 10 [3,5,24,40] poolX1 treeX1 = true := by decide +kernel

theorem outputX1 : walkOut24 10 [] treeX1 = X1 := by rfl
end Phase75
