module
public import Reach5
public import Swap5
public import Middle73
public import Load73
@[expose] public section


namespace Phase73
open Review72 Phase72

theorem fifth_forced (e : Nat) (U : List Nat)
    (opt : Optimal (3::5::25::41::e::U))
    (h : go (fun L => decide (L = 3::5::25::41::e::U)) 14 [] rowPool 40 = true) :
    e = 50 := by
  obtain ⟨w,eq|eq|hi⟩ := middle e U h
  · exact eq
  · subst e
    exact (swap52 U opt).elim
  · obtain ⟨a,b,V,p,pr⟩ := pair5_needed (e::U) h hi
    exact (swap5 e a b U V opt p pr w (hi e List.mem_cons_self)).elim

theorem block_except50 (x y z : Node) (hx : x ∈ frontier 11 3 root)
    (hy : y ∈ children 10 x) (hz : z ∈ children 9 y)
    (e : Nat) (rows : z.rows = [3,5,25,41,e]) (ne : e ≠ 50) : Blocked 9 z := by
  intro L opt path _
  have step : z ∈ frontier 9 1 y := by simpa [frontier] using hz
  have p := (frontier_eq _ 9 1 y).symm.trans (List.any_eq_true.mpr ⟨z,step,path⟩)
  have q : solve (fun l => decide (l = L)) 10 y = true := by rw [solve,goTurbo_eq]; exact p
  have main := to_root x y hx hy _ q
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨U,eq⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [rows] at eq
  subst L
  exact ne (fifth_forced e U opt main)

theorem nineteen_blocked (z : Node) (hz : z ∈ actual41)
    (ne : z.rows ≠ [3,5,25,41,50]) : Blocked 9 z := by
  obtain ⟨y,hy,yy,yz⟩ := (actual41_mem z).mp hz
  obtain ⟨x,hx,xx,xy⟩ := (actual25_mem y).mp hy
  obtain ⟨e,eq⟩ := actual41_shape x y z hx xx xy yy yz
  exact block_except50 x y z hx xy yz e eq (fun h => ne (h ▸ eq))

def Last25 : Prop := ∀ z ∈ actual41, z.rows = [3,5,25,41,50] → Blocked 9 z

theorem block25_child (last : Last25) (x : Node) (hx : x ∈ frontier 11 3 root)
    (xx : x.rows = [3,5,25]) (y : Node) (hy : y ∈ children 10 x) (prev : y.rows ∉ cuts4) :
    Blocked 10 y := by
  have mem := (actual25_mem y).mpr ⟨x,hx,xx,hy⟩
  have key : y.rows ∈ seven := by
    rw [← actual25_after_cuts,List.mem_filter]
    exact ⟨List.mem_map_of_mem mem,by simpa using prev⟩
  change y.rows ∈ [3,5,25,41]::cuts73 at key
  rcases List.mem_cons.mp key with yy | c
  · apply block_children 9 y
    intro z hz
    have r := (actual41_mem z).mpr ⟨y,mem,yy,hz⟩
    by_cases eq : z.rows = [3,5,25,41,50]
    · exact last z r eq
    · exact nineteen_blocked z r eq
  · exact six_blocked x y hx hy c

def Others : Prop :=
  ∀ x ∈ frontier 11 3 root, x.rows ∈ five → x.rows ≠ [3,5,25] →
    ∀ y ∈ children 10 x, y.rows ∉ cuts4 → Blocked 10 y

theorem combine73 (rest : Others) (last : Last25) :
    ∀ x ∈ frontier 11 3 root, x.rows ∈ five →
      ∀ y ∈ children 10 x, y.rows ∉ cuts4 → Blocked 10 y := by
  intro x hx f
  by_cases xx : x.rows = [3,5,25]
  · exact block25_child last x hx xx
  · exact rest x hx f xx

end Phase73
