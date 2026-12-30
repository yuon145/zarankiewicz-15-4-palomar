module
public import Split19
public import Lists19
@[expose] public section


namespace Phase74
open Phase72 Phase73 Z15Review71 Phase72.DM

def Adj19 (a b : Nat) : Prop := ∀ m ∈ head19, 5 ≤ pc 8 (m ||| a ||| b)
instance (a b : Nat) : Decidable (Adj19 a b) := by unfold Adj19; infer_instance


def SideRule (pool : List Nat) (table : List (List Nat)) : Prop :=
    ∀ a ∈ pool, ∀ b ∈ pool, a ≤ b → Adj19 a b →
      ∀ c ∈ pool, b ≤ c → Adj19 a c → Adj19 b c → 5 ≤ pc 8 (a ||| b ||| c) → [a,b,c] ∈ table

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

theorem check6 : SideRule one6 side6 := by unfold SideRule; decide +kernel
theorem check7 : SideRule one7 side7 := by unfold SideRule; decide +kernel

theorem side_needed {L X pool : List Nat} {table : List (List Nat)}
    (sub : (head19 ++ X).Sublist L) (tr : Triple L)
    (size : X.length = 3) (ord : X.Pairwise (· ≤ ·)) (mem : X ⊆ pool)
    (rule : SideRule pool table) : X ∈ table := by
  have shape : ∃ a b c, X = [a,b,c] := by
    match X,size with
    | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,rfl⟩ := shape
  have adj (x y : Nat) (xy : [x,y].Sublist [a,b,c]) : Adj19 x y := by
    intro m hm
    exact tr m x y (((List.singleton_sublist.mpr hm).append xy).trans sub)
  have all := (List.sublist_append_right head19 [a,b,c]).trans sub
  obtain ⟨le,last⟩ := List.pairwise_cons.mp ord
  exact rule a (mem (by simp)) b (mem (by simp)) (le b (by simp))
    (adj a b ((List.singleton_sublist.mpr (by simp)).cons_cons a)) c (mem (by simp)) ((List.pairwise_cons.mp last).1 c (by simp))
    (adj a c ((List.singleton_sublist.mpr (by simp)).cons_cons a)) (adj b c ((List.Sublist.refl [b,c]).cons a)) (tr a b c all)

theorem get_sides {L A B C : List Nat} (g : Split19 L A B C) :
    A ∈ side6 ∧ B ∈ side7 ∧ C ∈ side67 := by
  obtain ⟨ab,oc,_⟩ := List.pairwise_append.mp g.sort
  obtain ⟨oa,ob,_⟩ := List.pairwise_append.mp ab
  have sa : A.Sublist (A ++ B ++ C) := (List.sublist_append_left A B).trans (List.sublist_append_left _ C)
  have sb : B.Sublist (A ++ B ++ C) := (List.sublist_append_right A B).trans (List.sublist_append_left _ C)
  have sub : (head19 ++ (A ++ B ++ C)).Sublist L := by rw [g.eq];exact List.Sublist.refl _
  refine ⟨side_needed ((sa.append_left _).trans sub) g.triple g.szA oa g.memA check6,
    side_needed ((sb.append_left _).trans sub) g.triple g.szB ob g.memB check7,?_⟩
  have shape : ∃ c d, C = [c,d] := by
    match C,g.szC with
    | [c,d], _ => exact ⟨c,d,rfl⟩
  obtain ⟨c,d,rfl⟩ := shape
  have test : ∀ c ∈ both67, ∀ d ∈ both67, c ≤ d → [c,d] ∈ side67 := by decide +kernel
  exact test c (g.memC (by simp)) d (g.memC (by simp)) ((List.pairwise_cons.mp oc).1 d (by simp))

end Phase74
