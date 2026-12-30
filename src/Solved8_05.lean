module
public import LinkChecked8
public import Branch8_05_000
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_05_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,280,134,84] 381878139963386340860580748383453038490446833926459197745028250760341015504947339863094982386891741960783754402314551863871196126310683795103053422575113519589073340899790979072 7 :=
  finish8 valid_b8_05_000 jobs_b8_05_000 ends_b8_05_000
    emp8
    (merge8 (seg8 0 21 (bank8_5s0 fin)) emp8)

end EightB
