module
public import SmallSix
public import No73
public import Scope73
@[expose] public section


namespace Review73
open Phase72 Review72 Phase73 Scope73 Z15Review71

def three : List Nat := [52,74,76]
def start (f : Nat) : List Nat := [3,5,25,41,50,f]

theorem sixth_forced (f : Nat) (U : List Nat)
    (opt : Optimal (3::5::25::41::50::f::U))
    (h : go (fun L => decide (L = 3::5::25::41::50::f::U)) 14 [] rowPool 40 = true) :
    f ∈ three := by
  have sf := small_six f U opt h
  have split : ∀ m ∈ [52,73,74,76], m = 73 ∨ m ∈ three := by decide +kernel
  rcases split f sf with bad|ok
  · subst f
    obtain ⟨_,wt,sat⟩ := stats_six _ h
    exact False.elim (no73_aux U opt h
      (fun m hm => (wt m (List.mem_cons_of_mem 73 hm)).2.1) (sat 7 (by decide)))
  · exact ok

theorem lift_step (x y : Node) (n : Nat) (hy : y ∈ children n x)
    (done : List Nat → Bool) (s : solve done n y = true) :
    solve done (n+1) x = true := by
  rw [solve,goTurbo_eq,← frontier_eq,List.any_eq_true]
  exact ⟨y,by simpa [frontier] using hy,s⟩

theorem sixth_blocked (z w : Node) (hz : z ∈ actual41) (hw : w ∈ children 8 z)
    (f : Nat) (rows : w.rows = start f) (no : f ∉ three) : Blocked 8 w := by
  obtain ⟨y,hy,_,hyz⟩ := (actual41_mem z).mp hz
  obtain ⟨x,hx,_,hxy⟩ := (actual25_mem y).mp hy
  intro L opt path _
  have main := to_root x y hx hxy _ (lift_step y z 9 hyz _ (lift_step z w 8 hw _ path))
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨U,eq⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [rows] at eq
  subst L
  exact no (sixth_forced f U opt main)

def actual50 : List Node :=
  (actual41.filter (fun z => z.rows == [3,5,25,41,50])).flatMap (children 8)

theorem actual50_mem (w : Node) : w ∈ actual50 ↔
    ∃ z ∈ actual41, z.rows = [3,5,25,41,50] ∧ w ∈ children 8 z := by
  simp only [actual50,List.mem_flatMap,List.mem_filter,beq_iff_eq,and_assoc]

def Case6 (f : Nat) : Prop := ∀ w ∈ actual50, w.rows = start f → Blocked 8 w

theorem shape6 (z w : Node) (eq : z.rows = [3,5,25,41,50]) (hw : w ∈ children 8 z) :
    ∃ f, w.rows = start f := by
  unfold children at hw
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
  exact ⟨f,by simp only [eq]; rfl⟩

theorem last25_iff_three : Last25 ↔ Case6 52 ∧ Case6 74 ∧ Case6 76 := by
  rw [last25_children_iff]
  constructor
  · intro h
    have allCases (f : Nat) : Case6 f := by
      intro w hw _
      obtain ⟨z,hz,e,c⟩ := (actual50_mem w).mp hw
      exact h z hz e w c
    exact ⟨allCases 52,allCases 74,allCases 76⟩
  · rintro ⟨a,b,c⟩ z hz e w hw
    obtain ⟨f,hf⟩ := shape6 z w e hw
    have h := (actual50_mem w).mpr ⟨z,hz,e,hw⟩
    by_cases mem : f ∈ three
    · simp only [three,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact a w h hf
      · exact b w h hf
      · exact c w h hf
    · exact sixth_blocked z w hz hw f hf mem

theorem previous_iff_three : PreviousJobs ↔ Others ∧ Case6 52 ∧ Case6 74 ∧ Case6 76 := by
  rw [previous_jobs_iff,last25_iff_three]

end Review73

#check @Review73.sixth_forced
#print axioms Review73.sixth_forced
#check @Review73.last25_iff_three
#print axioms Review73.last25_iff_three
#print axioms Review73.previous_iff_three
