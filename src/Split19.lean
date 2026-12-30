module
public import Force37
@[expose] public section


/-! The last eight rows are partitioned by membership in bits 6 and 7.
No representative list enters the split. Repetitions are allowed. -/
namespace Phase74
open Phase72 Z15Review71 Phase73 Phase72.DM

def head19 : List Nat := [3,12,19,37,42,52]
def one6 : List Nat := [69,70,73,74,76,84,88,97,98,100,104,112]
def one7 : List Nat := [133,134,137,138,140,148,152,161,162,164,168,176]
def both67 : List Nat := [193,194,196,200,208,224]

theorem filter_at (T : List Nat) (s : T.Pairwise (· ≤ ·)) (k : Nat) :
    ∃ A B : List Nat, T = A ++ B ∧ (∀ x ∈ A, x < k) ∧ (∀ x ∈ B, k ≤ x) := by
  induction T with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons y T ih =>
    obtain ⟨lo,t⟩ := List.pairwise_cons.mp s
    by_cases hy : y < k
    · obtain ⟨A,B,u,a,b⟩ := ih t
      refine ⟨y::A,B,by simp [u],?_,b⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact hy
      · exact a x m
    · refine ⟨[],y::T,rfl,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|m
      · omega
      · have := lo x m
        omega

theorem domain19 : ∀ m : Fin 256, pc 8 m.val = 3 → rowKey 52 ≤ rowKey m.val →
    5 ≤ pc 8 (3 ||| 19 ||| m.val) → 5 ≤ pc 8 (12 ||| 52 ||| m.val) →
    (m.val < 128 → m.val ∈ one6) ∧
    (128 ≤ m.val → m.val < 192 → m.val ∈ one7) ∧
    (192 ≤ m.val → m.val ∈ both67) := by decide +kernel

theorem sm_uniform (L : List Nat) (k v : Nat) (h : ∀ a ∈ L, bit a k = v) :
    sm L (fun a => bit a k) = L.length * v :=
  (sm_congr h).trans (sm_const L v)

theorem size332 (A B C : List Nat)
    (memA : A ⊆ one6) (memB : B ⊆ one7) (memC : C ⊆ both67)
    (sz : (A ++ B ++ C).length = 8)
    (cap : ∀ j, j < 8 → countCol (head19 ++ (A ++ B ++ C)) j = 5) :
    A.length = 3 ∧ B.length = 3 ∧ C.length = 2 := by
  have s6 := cap 6 (by decide)
  have s7 := cap 7 (by decide)
  rw [countCol_sum,sm_append,sm_append,sm_append,
      show sm head19 (fun a => bit a 6) = 0 by decide,
      sm_uniform A 6 1 (fun a ha => (by decide : ∀ x ∈ one6, bit x 6 = 1) a (memA ha)),
      sm_uniform B 6 0 (fun a ha => (by decide : ∀ x ∈ one7, bit x 6 = 0) a (memB ha)),
      sm_uniform C 6 1 (fun a ha => (by decide : ∀ x ∈ both67, bit x 6 = 1) a (memC ha))] at s6
  rw [countCol_sum,sm_append,sm_append,sm_append,
      show sm head19 (fun a => bit a 7) = 0 by decide,
      sm_uniform A 7 0 (fun a ha => (by decide : ∀ x ∈ one6, bit x 7 = 0) a (memA ha)),
      sm_uniform B 7 1 (fun a ha => (by decide : ∀ x ∈ one7, bit x 7 = 1) a (memB ha)),
      sm_uniform C 7 1 (fun a ha => (by decide : ∀ x ∈ both67, bit x 7 = 1) a (memC ha))] at s7
  rw [List.length_append,List.length_append] at sz
  omega

structure Split19 (L : List Nat) (A B C : List Nat) : Prop where
  eq : L = head19 ++ (A ++ B ++ C)
  triple : Triple L
  cap : ∀ k, k < 8 → countCol L k = 5
  memA : A ⊆ one6
  memB : B ⊆ one7
  memC : C ⊆ both67
  szA : A.length = 3
  szB : B.length = 3
  szC : C.length = 2
  sort : (A ++ B ++ C).Pairwise (· ≤ ·)

theorem split19 (T : List Nat)
    (h : go (fun L => decide (L = head19 ++ T)) 14 [] rowPool 40 = true) :
    ∃ A B C, Split19 (head19 ++ T) A B C := by
  obtain ⟨len,w,cap,tr⟩ := facts19 (37::42::52::T) h
  have sz : T.length = 8 := by simp only [List.length_cons] at len; omega
  have wt (m : Nat) (hm : m ∈ T) := w m (List.mem_cons_of_mem 37
    (List.mem_cons_of_mem 42 (List.mem_cons_of_mem 52 hm)))
  have sorted := (from_root (3::12::19::37::42::52::T) h).2.1
  have s := List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail (rowSorted_tail
    (rowSorted_tail (rowSorted_tail sorted)))))
  have ord : T.Pairwise (· ≤ ·) := by
    apply List.Pairwise.imp_of_mem _ s.2
    intro x y hx hy le
    have i := (rowKey_le (wt x hx).1 (wt y hy).1).mp le
    rw [(wt x hx).2,(wt y hy).2] at i
    omega
  have good (m : Nat) (hm : m ∈ T) : (m < 128 → m ∈ one6) ∧ (128 ≤ m → m < 192 → m ∈ one7) ∧ (192 ≤ m → m ∈ both67) := by
    have q := List.singleton_sublist.mpr hm
    exact domain19 ⟨m,(wt m hm).1⟩ (wt m hm).2 (s.1 m hm)
      (tr 3 19 m ((((((q.cons 52).cons 42).cons 37).cons_cons 19).cons 12).cons_cons 3))
      (tr 12 52 m ((((((q.cons_cons 52).cons 42).cons 37).cons 19).cons_cons 12).cons 3))
  obtain ⟨A,Y,eq,ha,hy⟩ := filter_at T ord 128
  obtain ⟨B,C,e,hb,hc⟩ := filter_at Y (List.pairwise_append.mp (eq ▸ ord)).2.1 192
  subst Y
  have p : T = A ++ B ++ C := by rw [List.append_assoc];exact eq
  have ma : A ⊆ one6 := by
    intro a ha'
    exact (good a (eq.symm ▸ List.mem_append_left _ ha')).1 (ha a ha')
  have mb : B ⊆ one7 := by
    intro b hb'
    have m := List.mem_append_left C hb'
    exact (good b (eq.symm ▸ List.mem_append_right A m)).2.1 (hy b m) (hb b hb')
  have mc : C ⊆ both67 := by
    intro c hc'
    have m := List.mem_append_right B hc'
    exact (good c (eq.symm ▸ List.mem_append_right A m)).2.2 (hc c hc')
  have full : ∀ j, j < 8 → countCol (head19 ++ T) j = 5 := cap
  obtain ⟨a,b,c⟩ := size332 A B C ma mb mc (p ▸ sz) (p ▸ full)
  exact ⟨A,B,C,congrArg (head19 ++ ·) p,tr,full,ma,mb,mc,a,b,c,p ▸ ord⟩
end Phase74
