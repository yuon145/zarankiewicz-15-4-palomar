module
public import GraphDefs8
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def b8_07_000 : Tree8 := .step [] [(343,84),(571,41)]

theorem valid_b8_07_000 : check8 12 [896,608,280,134,84,41] 7029552803973744348141466418259346654483901747346744739219930599293892507166480456533674721393746381118387601718098558206345778289467649509200205153798514016256 5 b8_07_000 = true := by
  decide +kernel

theorem jobs_b8_07_000 : tasks8 12 b8_07_000 = [] := by
  decide +kernel

theorem ends_b8_07_000 : leaves8 12 [896,608,280,134,84,41] 5 b8_07_000 = [] := by
  decide +kernel

end EightB
