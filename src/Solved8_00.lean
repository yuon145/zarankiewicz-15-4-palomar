module
public import LinkChecked8
public import Branch8_00_000
public import Branch8_00_001
public import Branch8_00_002
public import Branch8_00_003
public import Branch8_00_004
public import Branch8_00_005
public import Branch8_00_006
public import Branch8_00_007
public import Branch8_00_008
public import Branch8_00_009
public import Branch8_00_010
public import Branch8_00_011
public import Branch8_00_012
public import Branch8_00_013
public import Branch8_00_014
public import Branch8_00_015
public import Branch8_00_016
public import Branch8_00_017
public import Branch8_00_018
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_00_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337,330,306,300,204] 3264094628761884233643532177812794374982620602512739089252352 3 :=
  finish8 valid_b8_00_000 jobs_b8_00_000 ends_b8_00_000
    emp8
    (merge8 (seg8 69 31 (bank8_0s0 fin)) (merge8 (seg8 0 12 (bank8_0s1 fin)) emp8))

theorem done_b8_00_001 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337,330,306,300] 254629497041810760783555712725651930789545320005526139542139457167371396607034376075608064 4 :=
  finish8 valid_b8_00_001 jobs_b8_00_001 ends_b8_00_001
    (ready8 (done_b8_00_000 fin) emp8)
    (merge8 (seg8 0 69 (bank8_0s0 fin)) (merge8 (seg8 12 8 (bank8_0s1 fin)) emp8))

theorem done_b8_00_002 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337,330,300] 258608082933089053920798770710826497893472854428377135871249925770093968490071223439458304 5 :=
  finish8 valid_b8_00_002 jobs_b8_00_002 ends_b8_00_002
    emp8
    (merge8 (seg8 74 26 (bank8_0s1 fin)) (merge8 (seg8 0 18 (bank8_0s2 fin)) emp8))

theorem done_b8_00_003 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337,330,306] 2291665473376296847052001401135030091847000024377969768531242199596558591618881781955035136 5 :=
  finish8 valid_b8_00_003 jobs_b8_00_003 ends_b8_00_003
    (ready8 (done_b8_00_001 fin) emp8)
    (merge8 (seg8 20 54 (bank8_0s1 fin)) emp8)

theorem done_b8_00_004 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337,300] 258608083170231252678822338944727627368301650814041912835846451333029691445271441444962304 6 :=
  finish8 valid_b8_00_004 jobs_b8_00_004 ends_b8_00_004
    emp8
    (merge8 (seg8 22 5 (bank8_0s2 fin)) emp8)

theorem done_b8_00_005 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306,297,204] 3464961883545969893396701498215093643598292316454717719838720 4 :=
  finish8 valid_b8_00_005 jobs_b8_00_005 ends_b8_00_005
    emp8
    (merge8 (seg8 97 3 (bank8_0s2 fin)) (merge8 (seg8 0 8 (bank8_0s3 fin)) emp8))

theorem done_b8_00_006 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306,297,293] 2497432806573452109479339686768500606911881710862476817213685760 4 :=
  finish8 valid_b8_00_006 jobs_b8_00_006 ends_b8_00_006
    emp8
    (merge8 (seg8 53 32 (bank8_0s2 fin)) emp8)

theorem done_b8_00_007 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306,297,201] 200868987131206602012571063655318208857971537823858172100608 4 :=
  finish8 valid_b8_00_007 jobs_b8_00_007 ends_b8_00_007
    emp8
    (merge8 (seg8 8 15 (bank8_0s3 fin)) emp8)

theorem done_b8_00_008 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306,300] 274522731225927630530056175777767737973492300906524476005915425997204578803280022759014400 5 :=
  finish8 valid_b8_00_008 jobs_b8_00_008 ends_b8_00_008
    emp8
    (merge8 (seg8 27 26 (bank8_0s2 fin)) emp8)

theorem done_b8_00_009 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306,297] 15914587347293495797200372280762935593734456501386970021124250181232083376120974482079744 5 :=
  finish8 valid_b8_00_009 jobs_b8_00_009 ends_b8_00_009
    (ready8 (done_b8_00_006 fin) (ready8 (done_b8_00_005 fin) (ready8 (done_b8_00_007 fin) emp8)))
    (merge8 (seg8 85 12 (bank8_0s2 fin)) (merge8 (seg8 23 9 (bank8_0s3 fin)) emp8))

theorem done_b8_00_010 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,305,269] 2497432806771795419684791183603759082929473912028283330392752128 5 :=
  finish8 valid_b8_00_010 jobs_b8_00_010 ends_b8_00_010
    emp8
    (merge8 (seg8 40 9 (bank8_0s3 fin)) emp8)

theorem done_b8_00_011 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,305,275] 948568795032094275407326315579831183413589667733325540025357341823469197251837952 5 :=
  finish8 valid_b8_00_011 jobs_b8_00_011 ends_b8_00_011
    emp8
    (merge8 (seg8 38 2 (bank8_0s3 fin)) emp8)

theorem done_b8_00_012 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,305] 2041014624119878255249840056262537009267997471552592172484758986875064811792940679125008384 6 :=
  finish8 valid_b8_00_012 jobs_b8_00_012 ends_b8_00_012
    (ready8 (done_b8_00_011 fin) (ready8 (done_b8_00_010 fin) emp8))
    (merge8 (seg8 36 2 (bank8_0s3 fin)) (merge8 (seg8 49 1 (bank8_0s3 fin)) emp8))

theorem done_b8_00_013 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,330,306] 67496709950263968477388763893287247052677935602588928125351512547766593366241902026507157504 6 :=
  finish8 valid_b8_00_013 jobs_b8_00_013 ends_b8_00_013
    (ready8 (done_b8_00_008 fin) (ready8 (done_b8_00_009 fin) emp8))
    (merge8 (seg8 32 4 (bank8_0s3 fin)) emp8)

theorem done_b8_00_014 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,329,305] 2550273617254930981784857205458201916428211209386172444947548923807316898801064254684266496 6 :=
  finish8 valid_b8_00_014 jobs_b8_00_014 ends_b8_00_014
    emp8
    emp8

theorem done_b8_00_015 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,337] 2187250857958217463367950608812524873009822066875813084648660251606926063980591319475015396630724608 7 :=
  finish8 valid_b8_00_015 jobs_b8_00_015 ends_b8_00_015
    (ready8 (done_b8_00_003 fin) (ready8 (done_b8_00_002 fin) (ready8 (done_b8_00_004 fin) emp8)))
    (merge8 (seg8 18 4 (bank8_0s2 fin)) emp8)

theorem done_b8_00_016 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340,329] 17088094409008969589868609753971941616025280622806762909380073132498045288536552347322402530656256 7 :=
  finish8 valid_b8_00_016 jobs_b8_00_016 ends_b8_00_016
    (ready8 (done_b8_00_014 fin) emp8)
    emp8

theorem done_b8_00_017 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518,340] 283334408539213152039289538800115148271415771134360216369879147486084290011333665663361976258640478208 8 :=
  finish8 valid_b8_00_017 jobs_b8_00_017 ends_b8_00_017
    (ready8 (done_b8_00_015 fin) (ready8 (done_b8_00_013 fin) (ready8 (done_b8_00_012 fin) (ready8 (done_b8_00_016 fin) emp8))))
    emp8

theorem done_b8_00_018 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,518] 3091764339682081672875210836503863077624268147859705717687668163009545298037984907284301411792585752576 9 :=
  finish8 valid_b8_00_018 jobs_b8_00_018 ends_b8_00_018
    (ready8 (done_b8_00_017 fin) emp8)
    emp8

end EightB
