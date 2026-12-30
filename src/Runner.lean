module
public import Reduction
public import FastExtend
public import Turbo
@[expose] public section


namespace Phase72
def fastFinish (U : List Nat) := fastExtend 7 (front U) (26 + cost 8 U)

theorem fastFinish_eq : fastFinish = finish := by
  funext U
  exact fastExtend_eq 7 _ _

def runSearch (depth : Nat) := goTurbo fastFinish depth [] rowPool 40

theorem runSearch_eq : runSearch 14 = search := by
  unfold runSearch
  rw [goTurbo_eq, fastFinish_eq]
  rfl
end Phase72
