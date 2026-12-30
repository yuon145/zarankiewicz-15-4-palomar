module
public import Tree24X0
public import Tree24Y0
public import Tree24X1
public import Tree24Y1
public import Tree24X2
public import Tree24Y2
public import Tree24X3
public import Tree24Y3
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000

private theorem sideEq24 {A B C D : List (List Nat)} {X Y : List Nat}
    (eq1 : A = C) (eq2 : B = D) (h : X ∈ A ∧ Y ∈ B) : X ∈ C ∧ Y ∈ D := by
  rw [← eq1, ← eq2]
  exact h

theorem highOn24 (P T : List Nat) (eq : P = 3::5::24::T)
    (h : go (fun l => decide (l = P)) 14 [] rowPool 40 = true) : sm P up24 ≤ 1 := by
  subst P
  exact high24 T h

theorem sides0 (X Y Z : List Nat) (opt : Optimal ([3,5,24] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,5,24] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X0 ∧ Y ∈ Y0 := by
  exact sideEq24 outputX0 outputY0 (bothSides24 [3,5,24] X Y Z poolX0 poolY0 11 treeX0 treeY0
    validateX0 validateY0 domainX0 domainY0 (by decide) opt h
    (highOn24 ([3,5,24] ++ X ++ Y ++ Z) ([] ++ X ++ Y ++ Z) rfl h) xx yy)

theorem sides1 (X Y Z : List Nat) (opt : Optimal ([3,5,24,40] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,5,24,40] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X1 ∧ Y ∈ Y1 := by
  exact sideEq24 outputX1 outputY1 (bothSides24 [3,5,24,40] X Y Z poolX1 poolY1 10 treeX1 treeY1
    validateX1 validateY1 domainX1 domainY1 (by decide) opt h
    (highOn24 ([3,5,24,40] ++ X ++ Y ++ Z) ([40] ++ X ++ Y ++ Z) rfl h) xx yy)

theorem sides2 (X Y Z : List Nat) (opt : Optimal ([3,5,24,96] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,5,24,96] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X2 ∧ Y ∈ Y2 := by
  exact sideEq24 outputX2 outputY2 (bothSides24 [3,5,24,96] X Y Z poolX2 poolY2 10 treeX2 treeY2
    validateX2 validateY2 domainX2 domainY2 (by decide) opt h
    (highOn24 ([3,5,24,96] ++ X ++ Y ++ Z) ([96] ++ X ++ Y ++ Z) rfl h) xx yy)

theorem sides3 (X Y Z : List Nat) (opt : Optimal ([3,5,24,40,192] ++ X ++ Y ++ Z))
    (h : go (fun l => decide (l = [3,5,24,40,192] ++ X ++ Y ++ Z)) 14 [] rowPool 40 = true)
    (xx : ∀ m ∈ X, pc 8 m = 3 ∧ m < 128)
    (yy : ∀ m ∈ Y, pc 8 m = 3 ∧ 128 ≤ m) :
    X ∈ X3 ∧ Y ∈ Y3 := by
  exact sideEq24 outputX3 outputY3 (bothSides24 [3,5,24,40,192] X Y Z poolX3 poolY3 9 treeX3 treeY3
    validateX3 validateY3 domainX3 domainY3 (by decide) opt h
    (highOn24 ([3,5,24,40,192] ++ X ++ Y ++ Z) ([40,192] ++ X ++ Y ++ Z) rfl h) xx yy)
end Phase75
