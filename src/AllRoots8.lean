module
public import SeedCoverage8
public import Solved8_00
public import Solved8_01
public import Solved8_02
public import Solved8_03
public import Solved8_04
public import Solved8_05
public import Solved8_06
public import Solved8_07
public import Solved8_08
public import Solved8_09
public import Solved8_10
public import Solved8_11
public import Solved8_12
public import Solved8_13
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem all_roots (fin : ∀ S ∈ finals, DoneAt S) (P : List Nat) (h : P ∈ tops) :
    ∃ D, start8 P D ∧ Complete P D (17-2*P.length) :=
  rootAssembly8 Complete
    (done_b8_00_018 fin)
    (done_b8_01_093 fin)
    (done_b8_02_001 fin)
    (done_b8_03_000 fin)
    (done_b8_04_018 fin)
    (done_b8_05_000 fin)
    (done_b8_06_000 fin)
    (done_b8_07_000 fin)
    (done_b8_08_000 fin)
    (done_b8_09_070 fin)
    (done_b8_10_038 fin)
    (done_b8_11_000 fin)
    (done_b8_12_001 fin)
    (done_b8_13_004 fin)
    P h

end EightB
#print axioms EightB.all_roots
