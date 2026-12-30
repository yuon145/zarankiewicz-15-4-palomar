module
public import Tree48X0
public import Tree48Y0
public import Tree48X1
public import Tree48Y1
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000

private theorem sideEq48 {A B C D : List (List Nat)} {X Y : List Nat}
    (eq1 : A = C) (eq2 : B = D) (h : X ∈ A ∧ Y ∈ B) : X ∈ C ∧ Y ∈ D := by
  rw [← eq1, ← eq2]
  exact h

theorem sides0 (X Y Z : List Nat) (opt : Optimal ([3,12,48] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,12,48] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X0 ∧ Y ∈ Y0 := by
  exact sideEq48 outputX0 outputY0 (bothSides48 [3,12,48] X Y Z poolX0 poolY0 11 treeX0 treeY0
    validateX0 validateY0 domainX0 domainY0 (by decide) opt h xx yy)

theorem sides1 (X Y Z : List Nat) (opt : Optimal ([3,12,48,192] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,12,48,192] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X1 ∧ Y ∈ Y1 := by
  exact sideEq48 outputX1 outputY1 (bothSides48 [3,12,48,192] X Y Z poolX1 poolY1 10 treeX1 treeY1
    validateX1 validateY1 domainX1 domainY1 (by decide) opt h xx yy)

end Review75
#print axioms Review75.sides0
#print axioms Review75.sides1
