module
public import LinkChecked8
public import Branch8_02_000
public import Branch8_02_001
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_02_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,69,531] 719837588137199020735111995150749635365918398868256031150847256858475057443950558371530145792 6 :=
  finish8 valid_b8_02_000 jobs_b8_02_000 ends_b8_02_000
    emp8
    (merge8 (seg8 0 20 (bank8_2s0 fin)) emp8)

theorem done_b8_02_001 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,69] 7057011994614266787001394021455672227352979488547317960857508436043458230120927620602726422595126032152026526509310757196172126619634290355507431109387194728448 7 :=
  finish8 valid_b8_02_001 jobs_b8_02_001 ends_b8_02_001
    (ready8 (done_b8_02_000 fin) emp8)
    (merge8 (seg8 20 2 (bank8_2s0 fin)) emp8)

end EightB
