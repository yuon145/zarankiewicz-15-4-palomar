module
public import GraphDefs8
public import LinkDefs8
@[expose] public section


namespace EightB

def task8_ok (a : List Nat × Nat × Nat) : Prop := Complete a.1 a.2.1 a.2.2

theorem ready8 {W : List Nat} {D n : Nat} {rest : List (List Nat × Nat × Nat)}
    (p : Complete W D n) (h : Universal8 task8_ok rest) :
    Universal8 task8_ok ((W,D,n) :: rest) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | r
  · exact p
  · exact h a r

end EightB
