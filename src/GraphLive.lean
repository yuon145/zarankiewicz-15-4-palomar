module
public import GraphCore
public import Degree73
public import Degree81
public import Degree97
public import Degree137
public import Degree145
public import Degree161
public import Degree193
@[expose] public section


/-! Every marked path 3,5,25,41,50 occurs in the supplied 1,216-row
cover. This is one-way coverage. No claim about the feasibility of any
other word in that list is made. -/
namespace Review73
open Phase72 Phase73

theorem selected_mem (a : Nat) (ha : a ∈ poolA) (w : List Nat)
    (hw : w ∈ selected a) : w ∈ live1216 := by
  have sub (ix : List Nat) (eq : selected a = ix.map lookup1216) : w ∈ live1216 := by
    rw [eq] at hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact lookup_mem i
  simp only [poolA,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub _ live73
  · exact sub _ live81
  · exact sub _ live97
  · exact sub _ live137
  · exact sub _ live145
  · exact sub _ live161
  · exact sub _ live193

theorem graph1216_mem (U : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::U)) 14 [] rowPool 40 = true) :
    3::5::25::41::50::U ∈ live1216 := by
  obtain ⟨a,ha,w⟩ := path_select _ h
  exact selected_mem a ha _ w

theorem graph1216 (U : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::U)) 14 [] rowPool 40 = true) :
    ∃ t ∈ live1216, 3::5::25::41::50::U = t :=
  ⟨_,graph1216_mem _ h,rfl⟩

set_option maxRecDepth 30000 in
theorem live_length : live1216.length = 1216 := by decide +kernel

end Review73
#check @Review73.graph1216
#print axioms Review73.graph1216
#print axioms Review73.graph1216_mem
#print axioms Review73.live_length
