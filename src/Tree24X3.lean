module
public import Words24
public import Walk24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option pp.maxSteps 300

def poolX3 : List Nat := [73,74,76,81,82,84,97,98,100]

theorem domainX3 : sideDomain24 [3,5,24,40,192] poolX3 (fun m => pc 8 m = 3 ∧ m < 128) := by
  intro U tr bd w m hm
  have test : ∀ x : Fin 256, pc 8 x.val = 3 → x.val < 128 →
      5 ≤ pc 8 (3 ||| 5 ||| x.val) →
      5 ≤ pc 8 (3 ||| 24 ||| x.val) →
      5 ≤ pc 8 (3 ||| 40 ||| x.val) →
      5 ≤ pc 8 (3 ||| 192 ||| x.val) →
      5 ≤ pc 8 (5 ||| 24 ||| x.val) →
      5 ≤ pc 8 (5 ||| 40 ||| x.val) →
      5 ≤ pc 8 (5 ||| 192 ||| x.val) →
      5 ≤ pc 8 (24 ||| 40 ||| x.val) →
      5 ≤ pc 8 (24 ||| 192 ||| x.val) →
      5 ≤ pc 8 (40 ||| 192 ||| x.val) →
      x.val ∈ poolX3 := by decide +kernel
  have q := List.singleton_sublist.mpr hm
  exact test ⟨m,bd m hm⟩ (w m hm).1 (w m hm).2
    (tr 3 5 m ((by decide : [3,5].Sublist [3,5,24,40,192]).append q))
    (tr 3 24 m ((by decide : [3,24].Sublist [3,5,24,40,192]).append q))
    (tr 3 40 m ((by decide : [3,40].Sublist [3,5,24,40,192]).append q))
    (tr 3 192 m ((by decide : [3,192].Sublist [3,5,24,40,192]).append q))
    (tr 5 24 m ((by decide : [5,24].Sublist [3,5,24,40,192]).append q))
    (tr 5 40 m ((by decide : [5,40].Sublist [3,5,24,40,192]).append q))
    (tr 5 192 m ((by decide : [5,192].Sublist [3,5,24,40,192]).append q))
    (tr 24 40 m ((by decide : [24,40].Sublist [3,5,24,40,192]).append q))
    (tr 24 192 m ((by decide : [24,192].Sublist [3,5,24,40,192]).append q))
    (tr 40 192 m ((by decide : [40,192].Sublist [3,5,24,40,192]).append q))

def treeX3 : Walk24 := .next [(73,.next [(82,.next [(84,.next [(98,.next [(100,.over 6)]),
   (100,.cut [5,3,24,40,192,73,84,82,100] [0,2,1,3,4,5,6,7])]),
   (98,.cut [24,40,3,5,192,73,82,98] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.cut [5,3,24,40,192,73,84] [0,2,1,3,4,5,6,7]),
   (98,.cut [3,5,40,24,192,73,98] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,192,73,100] [0,1,2,3,5,4,6,7])]),
   (74,.next [(76,.next [(81,.next [(97,.next [])]),
   (97,.cut [3,5,40,24,192,74,76,97] [0,1,2,3,5,4,6,7])]),
   (81,.next [(97,.cut [24,40,3,5,192,81,97,74] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.next [(97,.cut [3,5,40,24,192,74,97,84] [0,1,2,3,5,4,6,7]),
   (100,.next [])]),
   (97,.cut [3,5,40,24,192,74,97] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,192,74,100] [0,1,2,3,5,4,6,7])]),
   (76,.cut [5,3,24,40,192,76] [0,2,1,3,4,5,6,7]),
   (81,.cut [24,40,3,5,192,81] [3,4,5,0,1,2,6,7]),
   (82,.next [(84,.next [(97,.cut [3,5,40,24,192,97,82,84] [0,1,2,3,5,4,6,7]),
   (98,.next [(100,.next [])]),
   (100,.cut [5,3,24,40,192,84,82,100] [0,2,1,3,4,5,6,7])]),
   (97,.cut [3,5,40,24,192,97,82] [0,1,2,3,5,4,6,7]),
   (98,.cut [24,40,3,5,192,82,98] [3,4,5,0,1,2,6,7]),
   (100,.next [])]),
   (84,.cut [5,3,24,40,192,84] [0,2,1,3,4,5,6,7]),
   (97,.cut [3,5,40,24,192,97] [0,1,2,3,5,4,6,7]),
   (98,.cut [3,5,40,24,192,98] [0,1,2,3,5,4,6,7]),
   (100,.cut [3,5,40,24,192,100] [0,1,2,3,5,4,6,7])]

theorem validateX3 : walkValid24 true 9 [3,5,24,40,192] poolX3 treeX3 = true := by decide +kernel

theorem outputX3 : walkOut24 9 [] treeX3 = X3 := by rfl
end Phase75
