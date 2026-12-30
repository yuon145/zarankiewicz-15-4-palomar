module
public import LinkChecked8
public import Branch8_12_000
public import Branch8_12_001
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_12_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,280,7,596,526] 843407297253994971306325891272458728428740226971534724470742059410196343327896958148322087124582006784 7 :=
  finish8 valid_b8_12_000 jobs_b8_12_000 ends_b8_12_000
    emp8
    (merge8 (seg8 2 6 (bank8_12s0 fin)) emp8)

theorem done_b8_12_001 (fin : Universal8 DoneAt finals) :
    Complete [896,608,280,7] 357991959105158355441686967873599741998973675078381624897902765526910925478078572775809348042905370987561589035765813510223298694905796555367372292683465851657611171329985426227200 9 :=
  finish8 valid_b8_12_001 jobs_b8_12_001 ends_b8_12_001
    (ready8 (done_b8_12_000 fin) emp8)
    (merge8 (seg8 0 2 (bank8_12s0 fin)) emp8)

end EightB
