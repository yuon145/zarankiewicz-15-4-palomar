module
public import LinkChecked8
public import Branch8_06_000
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_06_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,280,134,84,42] 7139389566535834103581176831044648945960212712149037625770242014640861214015186518480808224616561597910167505994882236770098167668013975224359233915500315541504 5 :=
  finish8 valid_b8_06_000 jobs_b8_06_000 ends_b8_06_000
    emp8
    (merge8 (seg8 0 2 (bank8_6s0 fin)) emp8)

end EightB
