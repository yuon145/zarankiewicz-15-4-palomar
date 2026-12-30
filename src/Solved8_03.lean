module
public import LinkChecked8
public import Branch8_03_000
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_03_000 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,536,7] 3091901042852412440295178704884652329699169782941676200286571986665474287972532873754231089115885993984 9 :=
  finish8 valid_b8_03_000 jobs_b8_03_000 ends_b8_03_000
    emp8
    emp8

end EightB
