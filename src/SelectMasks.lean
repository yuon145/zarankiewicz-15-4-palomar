module
public import TenFrontier
public import Digits
@[expose] public section

namespace SelectMasks
open MasksTail Z15

theorem pair_in {f : I → Nat} {A : List I} (nd : A.Nodup) (t : Nat)
    (ht : t ∈ pairs (A.map f)) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ t = (f x &&& f y) := by
  induction A with
  | nil => simp [pairs] at ht
  | cons j A ih =>
    obtain ⟨nj,na⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,pairs,List.mem_append] at ht
    rcases ht with hit|hit
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      exact ⟨j,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun e => nj (e.symm ▸ hy),rfl⟩
    · obtain ⟨x,hx,y,hy,xy,eq⟩ := ih na hit
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,xy,eq⟩

theorem triple_in {f : I → Nat} {A : List I} (nd : A.Nodup) (t : Nat)
    (ht : t ∈ triples (A.map f)) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      t = (f x &&& (f y &&& f z)) := by
  induction A with
  | nil => simp [triples] at ht
  | cons j A ih =>
    obtain ⟨nj,na⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,triples,List.mem_append] at ht
    rcases ht with hit|hit
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
      obtain ⟨y,hy,z,hz,yz,rfl⟩ := pair_in na u hu
      exact ⟨j,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,
        fun e => nj (e.symm ▸ hy),fun e => nj (e.symm ▸ hz),yz,rfl⟩
    · obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,eq⟩ := ih na hit
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,
        xy,xz,yz,eq⟩
end SelectMasks
