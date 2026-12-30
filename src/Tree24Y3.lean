module
public import Words24
public import Walk24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option pp.maxSteps 300

def poolY3 : List Nat := [137,138,140,145,146,148,161,162,164]

theorem domainY3 : sideDomain24 [3,5,24,40,192] poolY3 (fun m => pc 8 m = 3 ∧ 128 ≤ m) := by
  intro U tr bd w m hm
  have test : ∀ x : Fin 256, pc 8 x.val = 3 → 128 ≤ x.val →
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
      x.val ∈ poolY3 := by decide +kernel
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

def treeY3 : Walk24 := .next [(137,.next [(146,.next [(148,.next [(162,.next [(164,.over 7)]),
   (164,.next [])]),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (148,.next [(162,.next [(164,.next [])]),
   (164,.next [])]),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (138,.next [(140,.next [(145,.next [(161,.next [])]),
   (161,.next [])]),
   (145,.next [(161,.next []),
   (164,.next [])]),
   (148,.next [(161,.next []),
   (164,.next [])]),
   (161,.next []),
   (164,.next [])]),
   (140,.next [(145,.next [(161,.next []),
   (162,.next [])]),
   (146,.next [(161,.next []),
   (162,.next [])]),
   (161,.next []),
   (162,.next [])]),
   (145,.next [(161,.next []),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (146,.next [(148,.next [(161,.next []),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (161,.next []),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (148,.next [(161,.next []),
   (162,.next [(164,.next [])]),
   (164,.next [])]),
   (161,.next []),
   (162,.next [(164,.next [])]),
   (164,.next [])]

theorem validateY3 : walkValid24 false 5 [3,5,24,40,192] poolY3 treeY3 = true := by decide +kernel

theorem outputY3 : walkOut24 5 [] treeY3 = Y3 := by rfl
end Phase75
