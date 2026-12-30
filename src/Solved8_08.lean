module
public import LinkChecked8
public import Branch8_08_000
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_08_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,280,134,81] 1266331655837136028966251778967077258919219030482716955050425961665391017940021816783271883871073071840375286121300412062137537914854857820102292720843476403325528369126044631040 7 :=
  finish8 valid_b8_08_000 jobs_b8_08_000 ends_b8_08_000
    emp8
    (merge8 (seg8 0 1 (bank8_8s0 fin)) emp8)

end EightB
