module
public import Words24
public import Walk24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option pp.maxSteps 300

def poolX2 : List Nat := [41,42,44,49,50,52,73,74,76,81,82,84]

theorem domainX2 : sideDomain24 [3,5,24,96] poolX2 (fun m => pc 8 m = 3 ∧ m < 128) := by
  intro U tr bd w m hm
  have test : ∀ x : Fin 256, pc 8 x.val = 3 → x.val < 128 →
      5 ≤ pc 8 (3 ||| 5 ||| x.val) →
      5 ≤ pc 8 (3 ||| 24 ||| x.val) →
      5 ≤ pc 8 (3 ||| 96 ||| x.val) →
      5 ≤ pc 8 (5 ||| 24 ||| x.val) →
      5 ≤ pc 8 (5 ||| 96 ||| x.val) →
      5 ≤ pc 8 (24 ||| 96 ||| x.val) →
      x.val ∈ poolX2 := by decide +kernel
  have q := List.singleton_sublist.mpr hm
  exact test ⟨m,bd m hm⟩ (w m hm).1 (w m hm).2
    (tr 3 5 m ((by decide : [3,5].Sublist [3,5,24,96]).append q))
    (tr 3 24 m ((by decide : [3,24].Sublist [3,5,24,96]).append q))
    (tr 3 96 m ((by decide : [3,96].Sublist [3,5,24,96]).append q))
    (tr 5 24 m ((by decide : [5,24].Sublist [3,5,24,96]).append q))
    (tr 5 96 m ((by decide : [5,96].Sublist [3,5,24,96]).append q))
    (tr 24 96 m ((by decide : [24,96].Sublist [3,5,24,96]).append q))

def treeX2 : Walk24 := .next [(41,.next [(50,.next [(52,.next [(74,.next [(76,.next [(81,.next [])]),
   (81,.next [])]),
   (76,.cut [5,3,24,96,41,52,50,76] [0,2,1,3,4,5,6,7]),
   (81,.next [])]),
   (74,.next [(76,.cut [3,5,96,24,41,74,76,50] [0,1,2,5,6,3,4,7]),
   (81,.next []),
   (84,.next [])]),
   (76,.next [(81,.next [])]),
   (81,.next []),
   (84,.next [])]),
   (52,.cut [5,3,24,96,41,52] [0,2,1,3,4,5,6,7]),
   (74,.cut [3,5,96,24,41,74] [0,1,2,5,6,3,4,7]),
   (76,.cut [3,5,96,24,41,76] [0,1,2,5,6,3,4,7]),
   (81,.next []),
   (82,.next [(84,.next [])]),
   (84,.cut [5,3,24,96,41,84] [0,2,1,3,4,5,6,7])]),
   (42,.next [(44,.next [(49,.cut [3,5,24,96,49,42,44] [0,1,2,4,3,5,6,7]),
   (73,.cut [3,5,24,96,73,42,44] [0,1,2,3,4,6,5,7]),
   (81,.cut [3,5,24,96,81,42,44] [0,1,2,4,3,6,5,7]),
   (82,.next [(84,.next [])]),
   (84,.cut [5,3,24,96,44,42,84] [0,2,1,3,4,5,6,7])]),
   (49,.cut [3,5,24,96,49,42] [0,1,2,4,3,5,6,7]),
   (52,.next [(73,.cut [3,5,24,96,73,42,52] [0,1,2,3,4,6,5,7]),
   (76,.next [(81,.cut [3,5,24,96,81,76,52,42] [0,1,2,4,3,6,5,7]),
   (82,.next [])]),
   (81,.cut [3,5,24,96,81,52,42] [0,1,2,4,3,6,5,7]),
   (82,.cut [5,3,24,96,52,42,82] [0,2,1,4,3,5,6,7])]),
   (73,.cut [3,5,24,96,73,42] [0,1,2,3,4,6,5,7]),
   (76,.cut [3,5,96,24,42,76] [0,1,2,5,6,3,4,7]),
   (81,.cut [3,5,24,96,81,42] [0,1,2,4,3,6,5,7]),
   (82,.next [(84,.cut [3,5,24,96,82,84,42] [0,1,2,4,3,6,5,7])]),
   (84,.next [])]),
   (44,.cut [5,3,24,96,44] [0,2,1,3,4,5,6,7]),
   (49,.cut [3,5,24,96,49] [0,1,2,4,3,5,6,7]),
   (50,.cut [3,5,24,96,50] [0,1,2,4,3,5,6,7]),
   (52,.cut [3,5,24,96,52] [0,1,2,4,3,5,6,7]),
   (73,.cut [3,5,24,96,73] [0,1,2,3,4,6,5,7]),
   (74,.cut [3,5,24,96,74] [0,1,2,3,4,6,5,7]),
   (76,.cut [3,5,24,96,76] [0,1,2,3,4,6,5,7]),
   (81,.cut [3,5,24,96,81] [0,1,2,3,4,6,5,7]),
   (82,.cut [3,5,24,96,82] [0,1,2,3,4,6,5,7]),
   (84,.cut [3,5,24,96,84] [0,1,2,3,4,6,5,7])]

theorem validateX2 : walkValid24 true 10 [3,5,24,96] poolX2 treeX2 = true := by decide +kernel

theorem outputX2 : walkOut24 10 [] treeX2 = X2 := by rfl
end Phase75
