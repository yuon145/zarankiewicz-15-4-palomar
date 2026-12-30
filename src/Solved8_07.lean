module
public import LinkChecked8
public import Branch8_07_000
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_07_000 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,280,134,84,41] 7029552803973744348141466418259346654483901747346744739219930599293892507166480456533674721393746381118387601718098558206345778289467649509200205153798514016256 5 :=
  finish8 valid_b8_07_000 jobs_b8_07_000 ends_b8_07_000
    emp8
    emp8

end EightB
