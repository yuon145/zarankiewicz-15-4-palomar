module
public import LinkChecked8
public import Branch8_01_000
public import Branch8_01_001
public import Branch8_01_002
public import Branch8_01_003
public import Branch8_01_004
public import Branch8_01_005
public import Branch8_01_006
public import Branch8_01_007
public import Branch8_01_008
public import Branch8_01_009
public import Branch8_01_010
public import Branch8_01_011
public import Branch8_01_012
public import Branch8_01_013
public import Branch8_01_014
public import Branch8_01_015
public import Branch8_01_016
public import Branch8_01_017
public import Branch8_01_018
public import Branch8_01_019
public import Branch8_01_020
public import Branch8_01_021
public import Branch8_01_022
public import Branch8_01_023
public import Branch8_01_024
public import Branch8_01_025
public import Branch8_01_026
public import Branch8_01_027
public import Branch8_01_028
public import Branch8_01_029
public import Branch8_01_030
public import Branch8_01_031
public import Branch8_01_032
public import Branch8_01_033
public import Branch8_01_034
public import Branch8_01_035
public import Branch8_01_036
public import Branch8_01_037
public import Branch8_01_038
public import Branch8_01_039
public import Branch8_01_040
public import Branch8_01_041
public import Branch8_01_042
public import Branch8_01_043
public import Branch8_01_044
public import Branch8_01_045
public import Branch8_01_046
public import Branch8_01_047
public import Branch8_01_048
public import Branch8_01_049
public import Branch8_01_050
public import Branch8_01_051
public import Branch8_01_052
public import Branch8_01_053
public import Branch8_01_054
public import Branch8_01_055
public import Branch8_01_056
public import Branch8_01_057
public import Branch8_01_058
public import Branch8_01_059
public import Branch8_01_060
public import Branch8_01_061
public import Branch8_01_062
public import Branch8_01_063
public import Branch8_01_064
public import Branch8_01_065
public import Branch8_01_066
public import Branch8_01_067
public import Branch8_01_068
public import Branch8_01_069
public import Branch8_01_070
public import Branch8_01_071
public import Branch8_01_072
public import Branch8_01_073
public import Branch8_01_074
public import Branch8_01_075
public import Branch8_01_076
public import Branch8_01_077
public import Branch8_01_078
public import Branch8_01_079
public import Branch8_01_080
public import Branch8_01_081
public import Branch8_01_082
public import Branch8_01_083
public import Branch8_01_084
public import Branch8_01_085
public import Branch8_01_086
public import Branch8_01_087
public import Branch8_01_088
public import Branch8_01_089
public import Branch8_01_090
public import Branch8_01_091
public import Branch8_01_092
public import Branch8_01_093
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem done_b8_01_000 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329,305,300] 854941258276045327684619101409080134345874707738475101687906304 3 :=
  finish8 valid_b8_01_000 jobs_b8_01_000 ends_b8_01_000
    emp8
    (merge8 (seg8 0 68 (bank8_1s0 fin)) emp8)

theorem done_b8_01_001 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329,305,298] 854941258276045327684619101409080134345874707738475101687906304 3 :=
  finish8 valid_b8_01_001 jobs_b8_01_001 ends_b8_01_001
    emp8
    (merge8 (seg8 68 32 (bank8_1s0 fin)) (merge8 (seg8 0 36 (bank8_1s1 fin)) emp8))

theorem done_b8_01_002 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329,305] 2546294970418107607835557111366663959597863708150173637645458562382358701503354727781367808 4 :=
  finish8 valid_b8_01_002 jobs_b8_01_002 ends_b8_01_002
    (ready8 (done_b8_01_000 fin) (ready8 (done_b8_01_001 fin) emp8))
    (merge8 (seg8 36 64 (bank8_1s1 fin)) (merge8 (seg8 0 50 (bank8_1s2 fin)) emp8))

theorem done_b8_01_003 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329,291] 854941258475078466662890784421730749604508994487298619120549888 4 :=
  finish8 valid_b8_01_003 jobs_b8_01_003 ends_b8_01_003
    emp8
    (merge8 (seg8 6 51 (bank8_1s3 fin)) emp8)

theorem done_b8_01_004 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329,300] 854941258467607270292855208703873512739663355690817491960856576 4 :=
  finish8 valid_b8_01_004 jobs_b8_01_004 ends_b8_01_004
    emp8
    (merge8 (seg8 50 28 (bank8_1s2 fin)) emp8)

theorem done_b8_01_005 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,305,269] 858155134372046196616049655385148998001734518002598016790298624 4 :=
  finish8 valid_b8_01_005 jobs_b8_01_005 ends_b8_01_005
    emp8
    (merge8 (seg8 43 51 (bank8_1s4 fin)) emp8)

theorem done_b8_01_006 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,305,300] 858155134364563308235703025593762459550919113726040687358509056 4 :=
  finish8 valid_b8_01_006 jobs_b8_01_006 ends_b8_01_006
    emp8
    (merge8 (seg8 87 13 (bank8_1s3 fin)) (merge8 (seg8 0 15 (bank8_1s4 fin)) emp8))

theorem done_b8_01_007 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,305] 2546294971366676402867651384279771344877553029835245276211068388198639635683744671462326272 5 :=
  finish8 valid_b8_01_007 jobs_b8_01_007 ends_b8_01_007
    (ready8 (done_b8_01_006 fin) (ready8 (done_b8_01_005 fin) emp8))
    (merge8 (seg8 15 28 (bank8_1s4 fin)) (merge8 (seg8 94 6 (bank8_1s4 fin)) (merge8 (seg8 0 24 (bank8_1s5 fin)) emp8)))

theorem done_b8_01_008 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,329] 67735424799012940661563062198451939680157217897274748547036270031931494217858571982927298560 5 :=
  finish8 valid_b8_01_008 jobs_b8_01_008 ends_b8_01_008
    (ready8 (done_b8_01_002 fin) (ready8 (done_b8_01_004 fin) (ready8 (done_b8_01_003 fin) emp8)))
    (merge8 (seg8 78 22 (bank8_1s2 fin)) (merge8 (seg8 0 6 (bank8_1s3 fin)) (merge8 (seg8 57 30 (bank8_1s3 fin)) emp8)))

theorem done_b8_01_009 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340,269] 858155134563608139224285762679942376395523165954940407063248896 5 :=
  finish8 valid_b8_01_009 jobs_b8_01_009 ends_b8_01_009
    emp8
    (merge8 (seg8 47 10 (bank8_1s5 fin)) emp8)

theorem done_b8_01_010 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,332,297] 8230786881623107234575282013196892438025731729326425541661687808 4 :=
  finish8 valid_b8_01_010 jobs_b8_01_010 ends_b8_01_010
    emp8
    (merge8 (seg8 15 85 (bank8_1s7 fin)) (merge8 (seg8 0 35 (bank8_1s8 fin)) emp8))

theorem done_b8_01_011 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,332,308] 254629497041810760783555719281959149839669646539476393872596496891493649161468166157631488 4 :=
  finish8 valid_b8_01_011 jobs_b8_01_011 ends_b8_01_011
    emp8
    (merge8 (seg8 58 42 (bank8_1s5 fin)) (merge8 (seg8 0 57 (bank8_1s6 fin)) emp8))

theorem done_b8_01_012 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,332,291] 8230786881623843831400496788267667095181420735950317733153865728 4 :=
  finish8 valid_b8_01_012 jobs_b8_01_012 ends_b8_01_012
    emp8
    (merge8 (seg8 35 64 (bank8_1s8 fin)) emp8)

theorem done_b8_01_013 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,332,306] 254629497041810760783555719281959149839669646539476393872596496891493649161468166157631488 4 :=
  finish8 valid_b8_01_013 jobs_b8_01_013 ends_b8_01_013
    emp8
    (merge8 (seg8 57 43 (bank8_1s6 fin)) (merge8 (seg8 0 15 (bank8_1s7 fin)) emp8))

theorem done_b8_01_014 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,330,297] 8230786881623107234575282013196892438025731729326425541661687808 4 :=
  finish8 valid_b8_01_014 jobs_b8_01_014 ends_b8_01_014
    emp8
    (merge8 (seg8 78 22 (bank8_1s9 fin)) (merge8 (seg8 0 77 (bank8_1s10 fin)) emp8))

theorem done_b8_01_015 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,330,291] 8230786881623843831400496788267667095181420735950317733153865728 4 :=
  finish8 valid_b8_01_015 jobs_b8_01_015 ends_b8_01_015
    emp8
    (merge8 (seg8 77 23 (bank8_1s10 fin)) (merge8 (seg8 0 28 (bank8_1s11 fin)) emp8))

theorem done_b8_01_016 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,297] 8262925642508287040086121255043715690076478020656985055661391872 5 :=
  finish8 valid_b8_01_016 jobs_b8_01_016 ends_b8_01_016
    emp8
    (merge8 (seg8 59 41 (bank8_1s11 fin)) (merge8 (seg8 0 32 (bank8_1s12 fin)) emp8))

theorem done_b8_01_017 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,330] 652110120509968636659823419068268145254945978694927816452124997786046541328946752713088040960 5 :=
  finish8 valid_b8_01_017 jobs_b8_01_017 ends_b8_01_017
    (ready8 (done_b8_01_014 fin) (ready8 (done_b8_01_015 fin) emp8))
    (merge8 (seg8 35 43 (bank8_1s9 fin)) (merge8 (seg8 28 28 (bank8_1s11 fin)) emp8))

theorem done_b8_01_018 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,291] 8262925642509023636911336030114490347232167027280877247153569792 5 :=
  finish8 valid_b8_01_018 jobs_b8_01_018 ends_b8_01_018
    emp8
    (merge8 (seg8 32 65 (bank8_1s12 fin)) emp8)

theorem done_b8_01_019 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337,332] 652110120509968636659823419068268145254945978694927816452124997786046541328946752713088040960 5 :=
  finish8 valid_b8_01_019 jobs_b8_01_019 ends_b8_01_019
    (ready8 (done_b8_01_011 fin) (ready8 (done_b8_01_013 fin) (ready8 (done_b8_01_010 fin) (ready8 (done_b8_01_012 fin) emp8))))
    (merge8 (seg8 99 1 (bank8_1s8 fin)) (merge8 (seg8 0 35 (bank8_1s9 fin)) emp8))

theorem done_b8_01_020 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,332,297] 9053539160283710255652766604475567690517099662143215473335992320 5 :=
  finish8 valid_b8_01_020 jobs_b8_01_020 ends_b8_01_020
    emp8
    (merge8 (seg8 62 29 (bank8_1s13 fin)) emp8)

theorem done_b8_01_021 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,332,308] 254629497041810760783555720104711428500272667616960985151271749382861581978258097831936000 5 :=
  finish8 valid_b8_01_021 jobs_b8_01_021 ends_b8_01_021
    emp8
    (merge8 (seg8 10 28 (bank8_1s13 fin)) emp8)

theorem done_b8_01_022 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,330,297] 9053539160283710255652766604475567690517099662143215473335992320 5 :=
  finish8 valid_b8_01_022 jobs_b8_01_022 ends_b8_01_022
    emp8
    (merge8 (seg8 18 21 (bank8_1s14 fin)) emp8)

theorem done_b8_01_023 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,329,305] 2546294970418107607835557119594186746203893918925019550432211087296038029671254044524412928 5 :=
  finish8 valid_b8_01_023 jobs_b8_01_023 ends_b8_01_023
    emp8
    (merge8 (seg8 47 53 (bank8_1s14 fin)) (merge8 (seg8 0 12 (bank8_1s15 fin)) emp8))

theorem done_b8_01_024 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,329,291] 9082464045081108677437736697208483274518188322655197935863595008 5 :=
  finish8 valid_b8_01_024 jobs_b8_01_024 ends_b8_01_024
    emp8
    (merge8 (seg8 22 17 (bank8_1s15 fin)) emp8)

theorem done_b8_01_025 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,332] 717295271752672191420413681098190998687253570313315261063760167417878110854190317242631061504 6 :=
  finish8 valid_b8_01_025 jobs_b8_01_025 ends_b8_01_025
    (ready8 (done_b8_01_021 fin) (ready8 (done_b8_01_020 fin) emp8))
    (merge8 (seg8 38 24 (bank8_1s13 fin)) (merge8 (seg8 91 9 (bank8_1s13 fin)) (merge8 (seg8 0 3 (bank8_1s14 fin)) emp8)))

theorem done_b8_01_026 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,340] 1093625430381560259189571330937522865092804051014946986380947520136373913516760776121135603392708608 6 :=
  finish8 valid_b8_01_026 jobs_b8_01_026 ends_b8_01_026
    (ready8 (done_b8_01_008 fin) (ready8 (done_b8_01_007 fin) (ready8 (done_b8_01_009 fin) emp8)))
    (merge8 (seg8 24 23 (bank8_1s5 fin)) (merge8 (seg8 57 1 (bank8_1s5 fin)) emp8))

theorem done_b8_01_027 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,330] 717295271752672191420413681098190998687253570313315261063760167417878110854190317242631061504 6 :=
  finish8 valid_b8_01_027 jobs_b8_01_027 ends_b8_01_027
    (ready8 (done_b8_01_022 fin) emp8)
    (merge8 (seg8 3 15 (bank8_1s14 fin)) (merge8 (seg8 39 8 (bank8_1s14 fin)) emp8))

theorem done_b8_01_028 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,337] 10936254278571475103197824198279177278487747380802727515783916753697689096398380389291943721686794240 6 :=
  finish8 valid_b8_01_028 jobs_b8_01_028 ends_b8_01_028
    (ready8 (done_b8_01_019 fin) (ready8 (done_b8_01_017 fin) (ready8 (done_b8_01_016 fin) (ready8 (done_b8_01_018 fin) emp8))))
    (merge8 (seg8 56 3 (bank8_1s11 fin)) (merge8 (seg8 97 3 (bank8_1s12 fin)) (merge8 (seg8 0 10 (bank8_1s13 fin)) emp8)))

theorem done_b8_01_029 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531,329] 719586937226048488267465682497680474003233134081149194663387966350247189470312231676866985984 6 :=
  finish8 valid_b8_01_029 jobs_b8_01_029 ends_b8_01_029
    (ready8 (done_b8_01_023 fin) (ready8 (done_b8_01_024 fin) emp8))
    (merge8 (seg8 12 10 (bank8_1s15 fin)) (merge8 (seg8 39 3 (bank8_1s15 fin)) emp8))

theorem done_b8_01_030 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,305,300] 854941258276045327863721961284779201451333445115682255167029248 4 :=
  finish8 valid_b8_01_030 jobs_b8_01_030 ends_b8_01_030
    emp8
    (merge8 (seg8 56 44 (bank8_1s15 fin)) (merge8 (seg8 0 51 (bank8_1s16 fin)) emp8))

theorem done_b8_01_031 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,305,209] 32188979622925194455747746594326874774329896634862294758588416 4 :=
  finish8 valid_b8_01_031 jobs_b8_01_031 ends_b8_01_031
    emp8
    (merge8 (seg8 1 63 (bank8_1s17 fin)) emp8)

theorem done_b8_01_032 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,305,298] 854941258276045327863721961284779201451333445115682255032811520 4 :=
  finish8 valid_b8_01_032 jobs_b8_01_032 ends_b8_01_032
    emp8
    (merge8 (seg8 51 49 (bank8_1s16 fin)) (merge8 (seg8 0 1 (bank8_1s17 fin)) emp8))

theorem done_b8_01_033 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,305] 2546294970418107607835557111366663959597863708329276497521157629487817438880570677353512960 5 :=
  finish8 valid_b8_01_033 jobs_b8_01_033 ends_b8_01_033
    (ready8 (done_b8_01_030 fin) (ready8 (done_b8_01_032 fin) (ready8 (done_b8_01_031 fin) emp8)))
    (merge8 (seg8 64 36 (bank8_1s17 fin)) (merge8 (seg8 0 27 (bank8_1s18 fin)) emp8))

theorem done_b8_01_034 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,291] 854941258475078466841993644297429816709967731864505772599672832 5 :=
  finish8 valid_b8_01_034 jobs_b8_01_034 ends_b8_01_034
    emp8
    (merge8 (seg8 74 26 (bank8_1s18 fin)) (merge8 (seg8 0 10 (bank8_1s19 fin)) emp8))

theorem done_b8_01_035 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,298] 854941258467607270471958068579572579845122093070276445253664768 5 :=
  finish8 valid_b8_01_035 jobs_b8_01_035 ends_b8_01_035
    emp8
    (merge8 (seg8 51 23 (bank8_1s18 fin)) emp8)

theorem done_b8_01_036 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329,300] 854941258467607270471958068579572579845122093070276445253664768 5 :=
  finish8 valid_b8_01_036 jobs_b8_01_036 ends_b8_01_036
    emp8
    (merge8 (seg8 27 24 (bank8_1s18 fin)) emp8)

theorem done_b8_01_037 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,305,300] 858155134364563308414805885469461526656415630035110797999341568 5 :=
  finish8 valid_b8_01_037 jobs_b8_01_037 ends_b8_01_037
    emp8
    (merge8 (seg8 29 21 (bank8_1s19 fin)) emp8)

theorem done_b8_01_038 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,305,298] 858155134364563308414805885469461526656415630035110797865123840 5 :=
  finish8 valid_b8_01_038 jobs_b8_01_038 ends_b8_01_038
    emp8
    (merge8 (seg8 50 13 (bank8_1s19 fin)) emp8)

theorem done_b8_01_039 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,305,209] 32188979622925194455747746594326874774367675566725251920330752 5 :=
  finish8 valid_b8_01_039 jobs_b8_01_039 ends_b8_01_039
    emp8
    (merge8 (seg8 84 9 (bank8_1s19 fin)) emp8)

theorem done_b8_01_040 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,305] 2546294971603818601625674952507244722175345865297845064681999330456945284041029667698802688 6 :=
  finish8 valid_b8_01_040 jobs_b8_01_040 ends_b8_01_040
    (ready8 (done_b8_01_037 fin) (ready8 (done_b8_01_038 fin) (ready8 (done_b8_01_039 fin) emp8)))
    (merge8 (seg8 63 21 (bank8_1s19 fin)) (merge8 (seg8 93 7 (bank8_1s19 fin)) emp8))

theorem done_b8_01_041 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,329] 67735424799012940661563062198451939680157217897453851406911969099036952955238039732313128960 6 :=
  finish8 valid_b8_01_041 jobs_b8_01_041 ends_b8_01_041
    (ready8 (done_b8_01_033 fin) (ready8 (done_b8_01_036 fin) (ready8 (done_b8_01_035 fin) (ready8 (done_b8_01_034 fin) emp8))))
    (merge8 (seg8 10 19 (bank8_1s19 fin)) emp8)

theorem done_b8_01_042 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,297] 858155134562859850567862793411337484759360910144279525244010496 6 :=
  finish8 valid_b8_01_042 jobs_b8_01_042 ends_b8_01_042
    emp8
    (merge8 (seg8 2 3 (bank8_1s20 fin)) emp8)

theorem done_b8_01_043 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340,300] 858155134556125251023041992764254905050204277989704988085977088 6 :=
  finish8 valid_b8_01_043 jobs_b8_01_043 ends_b8_01_043
    emp8
    (merge8 (seg8 0 1 (bank8_1s20 fin)) emp8)

theorem done_b8_01_044 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,329,305,300] 854941258276045327863721961284779201451333445115682255032811520 4 :=
  finish8 valid_b8_01_044 jobs_b8_01_044 ends_b8_01_044
    emp8
    (merge8 (seg8 7 41 (bank8_1s20 fin)) emp8)

theorem done_b8_01_045 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,329,305] 2546294970418107607835557111366663959597863708329276497521157629487817438880570677219295232 5 :=
  finish8 valid_b8_01_045 jobs_b8_01_045 ends_b8_01_045
    (ready8 (done_b8_01_044 fin) emp8)
    (merge8 (seg8 48 52 (bank8_1s20 fin)) (merge8 (seg8 0 24 (bank8_1s21 fin)) emp8))

theorem done_b8_01_046 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,329,300] 854941258467607270471958068579572579845122093070276445119447040 5 :=
  finish8 valid_b8_01_046 jobs_b8_01_046 ends_b8_01_046
    emp8
    (merge8 (seg8 24 11 (bank8_1s21 fin)) emp8)

theorem done_b8_01_047 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,305,300] 858155134364563308414805885469461526656415630035110797999341568 5 :=
  finish8 valid_b8_01_047 jobs_b8_01_047 ends_b8_01_047
    emp8
    (merge8 (seg8 59 18 (bank8_1s21 fin)) emp8)

theorem done_b8_01_048 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,305,298] 858155134364563308414805885469461526656415630035110797865123840 5 :=
  finish8 valid_b8_01_048 jobs_b8_01_048 ends_b8_01_048
    emp8
    (merge8 (seg8 77 10 (bank8_1s21 fin)) emp8)

theorem done_b8_01_049 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,305] 2546294971603818601625674952507244722175345865297845064681999330456945284041029667698802688 6 :=
  finish8 valid_b8_01_049 jobs_b8_01_049 ends_b8_01_049
    (ready8 (done_b8_01_047 fin) (ready8 (done_b8_01_048 fin) emp8))
    (merge8 (seg8 87 13 (bank8_1s21 fin)) (merge8 (seg8 0 7 (bank8_1s22 fin)) emp8))

theorem done_b8_01_050 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,329] 67735424799012940661563062198451939680157217897453851406911969099036952955238039732178911232 6 :=
  finish8 valid_b8_01_050 jobs_b8_01_050 ends_b8_01_050
    (ready8 (done_b8_01_045 fin) (ready8 (done_b8_01_046 fin) emp8))
    (merge8 (seg8 35 24 (bank8_1s21 fin)) emp8)

theorem done_b8_01_051 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,297] 858155134562859850567862793411337484759360910144279525244010496 6 :=
  finish8 valid_b8_01_051 jobs_b8_01_051 ends_b8_01_051
    emp8
    (merge8 (seg8 9 3 (bank8_1s22 fin)) emp8)

theorem done_b8_01_052 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338,300] 858155134556125251023041992764254905050204277989704988085977088 6 :=
  finish8 valid_b8_01_052 jobs_b8_01_052 ends_b8_01_052
    emp8
    (merge8 (seg8 7 1 (bank8_1s22 fin)) emp8)

theorem done_b8_01_053 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,308,297,212] 9691845278493558285721889354289906160910496631445294763999232 4 :=
  finish8 valid_b8_01_053 jobs_b8_01_053 ends_b8_01_053
    emp8
    (merge8 (seg8 14 74 (bank8_1s22 fin)) emp8)

theorem done_b8_01_054 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,308,297] 8262925640592667614182863041971480973244088057424616865063239680 5 :=
  finish8 valid_b8_01_054 jobs_b8_01_054 ends_b8_01_054
    (ready8 (done_b8_01_053 fin) emp8)
    (merge8 (seg8 88 12 (bank8_1s22 fin)) (merge8 (seg8 0 34 (bank8_1s23 fin)) emp8))

theorem done_b8_01_055 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,308,269] 8262925640593415903017691972828330850012233827963812781450330112 5 :=
  finish8 valid_b8_01_055 jobs_b8_01_055 ends_b8_01_055
    emp8
    (merge8 (seg8 34 13 (bank8_1s23 fin)) emp8)

theorem done_b8_01_056 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,306,297] 8262925640592667614182863041971480973244088057424616864929021952 5 :=
  finish8 valid_b8_01_056 jobs_b8_01_056 ends_b8_01_056
    emp8
    (merge8 (seg8 72 28 (bank8_1s23 fin)) (merge8 (seg8 0 27 (bank8_1s24 fin)) emp8))

theorem done_b8_01_057 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,306,210] 28924884996466637519646055205853438091056089162916406210101248 5 :=
  finish8 valid_b8_01_057 jobs_b8_01_057 ends_b8_01_057
    emp8
    (merge8 (seg8 49 9 (bank8_1s24 fin)) emp8)

theorem done_b8_01_058 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,297,212] 9691845661617443502194103943876662948487792556396273633067008 5 :=
  finish8 valid_b8_01_058 jobs_b8_01_058 ends_b8_01_058
    emp8
    (merge8 (seg8 63 37 (bank8_1s24 fin)) (merge8 (seg8 0 34 (bank8_1s25 fin)) emp8))

theorem done_b8_01_059 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,297,210] 28924886528213889547221491270080178607014535895849093161811968 5 :=
  finish8 valid_b8_01_059 jobs_b8_01_059 ends_b8_01_059
    emp8
    (merge8 (seg8 34 39 (bank8_1s25 fin)) emp8)

theorem done_b8_01_060 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,308] 254629498227521754573673560451464797213813628646903138571278191811782117042137034404167680 6 :=
  finish8 valid_b8_01_060 jobs_b8_01_060 ends_b8_01_060
    (ready8 (done_b8_01_054 fin) (ready8 (done_b8_01_055 fin) emp8))
    (merge8 (seg8 47 25 (bank8_1s23 fin)) emp8)

theorem done_b8_01_061 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,306] 254629498227521754573673560451464797213813628646903138571278191811782117042137034404167680 6 :=
  finish8 valid_b8_01_061 jobs_b8_01_061 ends_b8_01_061
    (ready8 (done_b8_01_056 fin) (ready8 (done_b8_01_057 fin) emp8))
    (merge8 (seg8 27 22 (bank8_1s24 fin)) (merge8 (seg8 58 1 (bank8_1s24 fin)) emp8))

theorem done_b8_01_062 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,291] 8262925642509023637090438889990189414337663543589947357794402304 6 :=
  finish8 valid_b8_01_062 jobs_b8_01_062 ends_b8_01_062
    emp8
    (merge8 (seg8 87 13 (bank8_1s25 fin)) (merge8 (seg8 0 10 (bank8_1s26 fin)) emp8))

theorem done_b8_01_063 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,297] 8262925642508287040265224114919414757181974536968306966115909632 6 :=
  finish8 valid_b8_01_063 jobs_b8_01_063 ends_b8_01_063
    (ready8 (done_b8_01_058 fin) (ready8 (done_b8_01_059 fin) emp8))
    (merge8 (seg8 73 14 (bank8_1s25 fin)) emp8)

theorem done_b8_01_064 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,269] 8262925642509035329100053045776264633950120307507502882503000064 6 :=
  finish8 valid_b8_01_064 jobs_b8_01_064 ends_b8_01_064
    emp8
    (merge8 (seg8 10 7 (bank8_1s26 fin)) emp8)

theorem done_b8_01_065 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,210] 28924886528962178385534913564200465241365272801992095461048320 6 :=
  finish8 valid_b8_01_065 jobs_b8_01_065 ends_b8_01_065
    emp8
    (merge8 (seg8 25 4 (bank8_1s26 fin)) emp8)

theorem done_b8_01_066 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,300] 8262925642501552440720403314272332177472515673340814373154717696 6 :=
  finish8 valid_b8_01_066 jobs_b8_01_066 ends_b8_01_066
    emp8
    (merge8 (seg8 59 2 (bank8_1s24 fin)) emp8)

theorem done_b8_01_067 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337,298] 8262925642501552440720403314272332177472515673340814373154717696 6 :=
  finish8 valid_b8_01_067 jobs_b8_01_067 ends_b8_01_067
    emp8
    (merge8 (seg8 61 2 (bank8_1s24 fin)) emp8)

theorem done_b8_01_068 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,305,269] 9085677920978076407569301529760146508134742251363937526160031744 6 :=
  finish8 valid_b8_01_068 jobs_b8_01_068 ends_b8_01_068
    emp8
    (merge8 (seg8 56 7 (bank8_1s26 fin)) emp8)

theorem done_b8_01_069 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,305] 2546294971603818601625674960734767508781376076072690977468751855457969502676085942314369024 7 :=
  finish8 valid_b8_01_069 jobs_b8_01_069 ends_b8_01_069
    (ready8 (done_b8_01_068 fin) emp8)
    (merge8 (seg8 63 12 (bank8_1s26 fin)) emp8)

theorem done_b8_01_070 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,340] 1093625430381560259426713529695546433320277428312739821843547308607304855775066424480672399442870272 7 :=
  finish8 valid_b8_01_070 jobs_b8_01_070 ends_b8_01_070
    (ready8 (done_b8_01_041 fin) (ready8 (done_b8_01_040 fin) (ready8 (done_b8_01_043 fin) (ready8 (done_b8_01_042 fin) emp8))))
    (merge8 (seg8 1 1 (bank8_1s20 fin)) (merge8 (seg8 5 2 (bank8_1s20 fin)) emp8))

theorem done_b8_01_071 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,308] 254629498227521754573673561274217075874416649724387729849953444312821456415843999476121600 7 :=
  finish8 valid_b8_01_071 jobs_b8_01_071 ends_b8_01_071
    emp8
    (merge8 (seg8 29 16 (bank8_1s26 fin)) emp8)

theorem done_b8_01_072 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,338] 1093625430381560259426713529695546433320277428312739821843547308607304855775066424480672399442870272 7 :=
  finish8 valid_b8_01_072 jobs_b8_01_072 ends_b8_01_072
    (ready8 (done_b8_01_050 fin) (ready8 (done_b8_01_049 fin) (ready8 (done_b8_01_052 fin) (ready8 (done_b8_01_051 fin) emp8))))
    (merge8 (seg8 8 1 (bank8_1s22 fin)) (merge8 (seg8 12 2 (bank8_1s22 fin)) emp8))

theorem done_b8_01_073 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,531] 3091678900200628921824570765854039132408349744226200035839869260493751658100550937774853818088201125888 7 :=
  finish8 valid_b8_01_073 jobs_b8_01_073 ends_b8_01_073
    (ready8 (done_b8_01_026 fin) (ready8 (done_b8_01_028 fin) (ready8 (done_b8_01_025 fin) (ready8 (done_b8_01_027 fin) (ready8 (done_b8_01_029 fin) emp8)))))
    (merge8 (seg8 42 14 (bank8_1s15 fin)) emp8)

theorem done_b8_01_074 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,337] 10936254278571475103434966397037200846715220758100520351246516542168620038656686037651480517736955904 7 :=
  finish8 valid_b8_01_074 jobs_b8_01_074 ends_b8_01_074
    (ready8 (done_b8_01_060 fin) (ready8 (done_b8_01_061 fin) (ready8 (done_b8_01_066 fin) (ready8 (done_b8_01_067 fin) (ready8 (done_b8_01_063 fin) (ready8 (done_b8_01_062 fin) (ready8 (done_b8_01_064 fin) (ready8 (done_b8_01_065 fin) emp8))))))))
    (merge8 (seg8 17 8 (bank8_1s26 fin)) emp8)

theorem done_b8_01_075 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,306] 254629498227521754573673561274217075874416649724387729849953444312821456415843999476121600 7 :=
  finish8 valid_b8_01_075 jobs_b8_01_075 ends_b8_01_075
    emp8
    (merge8 (seg8 45 11 (bank8_1s26 fin)) emp8)

theorem done_b8_01_076 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581,277] 9085677921169638349288992320550985370646264475765039241392816128 7 :=
  finish8 valid_b8_01_076 jobs_b8_01_076 ends_b8_01_076
    emp8
    emp8

theorem done_b8_01_077 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,305,209] 32188979622971962508142335487710026514276931806227217323655168 5 :=
  finish8 valid_b8_01_077 jobs_b8_01_077 ends_b8_01_077
    emp8
    (merge8 (seg8 94 6 (bank8_1s26 fin)) (merge8 (seg8 0 11 (bank8_1s27 fin)) emp8))

theorem done_b8_01_078 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,305,300] 855142125531624469700559295439704998516595755661234842464419840 5 :=
  finish8 valid_b8_01_078 jobs_b8_01_078 ends_b8_01_078
    emp8
    (merge8 (seg8 76 15 (bank8_1s26 fin)) emp8)

theorem done_b8_01_079 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,305] 2546294970418107607835557111366864826853442850166113831676083426553079749426158449022992384 6 :=
  finish8 valid_b8_01_079 jobs_b8_01_079 ends_b8_01_079
    (ready8 (done_b8_01_078 fin) (ready8 (done_b8_01_077 fin) emp8))
    (merge8 (seg8 91 3 (bank8_1s26 fin)) (merge8 (seg8 11 28 (bank8_1s27 fin)) emp8))

theorem done_b8_01_080 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,300] 855142125723186412308795402734498376910384403624836231805796352 6 :=
  finish8 valid_b8_01_080 jobs_b8_01_080 ends_b8_01_080
    emp8
    (merge8 (seg8 39 3 (bank8_1s27 fin)) emp8)

theorem done_b8_01_081 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,202] 200869369506802980171363359124957440076952600243061919842304 6 :=
  finish8 valid_b8_01_081 jobs_b8_01_081 ends_b8_01_081
    emp8
    (merge8 (seg8 47 1 (bank8_1s27 fin)) emp8)

theorem done_b8_01_082 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329,298] 855142125723186412308795402734500278386284745968938476860604416 6 :=
  finish8 valid_b8_01_082 jobs_b8_01_082 ends_b8_01_082
    emp8
    (merge8 (seg8 42 1 (bank8_1s27 fin)) emp8)

theorem done_b8_01_083 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,329] 67751339142578053834112034430392838814296011636116203868024992278663996826155839314416631808 7 :=
  finish8 valid_b8_01_083 jobs_b8_01_083 ends_b8_01_083
    (ready8 (done_b8_01_079 fin) (ready8 (done_b8_01_080 fin) (ready8 (done_b8_01_082 fin) (ready8 (done_b8_01_081 fin) emp8))))
    (merge8 (seg8 43 4 (bank8_1s27 fin)) emp8)

theorem done_b8_01_084 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,297] 858356001818438992404700127566265817125974792885094134386262016 7 :=
  finish8 valid_b8_01_084 jobs_b8_01_084 ends_b8_01_084
    emp8
    (merge8 (seg8 48 7 (bank8_1s27 fin)) emp8)

theorem done_b8_01_085 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,300] 858356001811704392859879326919183237416818160730519597228228608 7 :=
  finish8 valid_b8_01_085 jobs_b8_01_085 ends_b8_01_085
    emp8
    emp8

theorem done_b8_01_086 (_fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340,298] 858356001811704392859879326919183237416818160730519597228228608 7 :=
  finish8 valid_b8_01_086 jobs_b8_01_086 ends_b8_01_086
    emp8
    emp8

theorem done_b8_01_087 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,337,297,212,202] 3264093483131672775793999879657126310693882680825530112016384 5 :=
  finish8 valid_b8_01_087 jobs_b8_01_087 ends_b8_01_087
    emp8
    (merge8 (seg8 55 30 (bank8_1s27 fin)) emp8)

theorem done_b8_01_088 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,337,297] 8263126509763866182102061449074343089548588419709121575258161152 7 :=
  finish8 valid_b8_01_088 jobs_b8_01_088 ends_b8_01_088
    (ready8 (done_b8_01_087 fin) emp8)
    (merge8 (seg8 85 15 (bank8_1s27 fin)) (merge8 (seg8 0 11 (bank8_1s28 fin)) emp8))

theorem done_b8_01_089 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,337,212] 9691845662412500392902115131382636624137136829166770098044928 7 :=
  finish8 valid_b8_01_089 jobs_b8_01_089 ends_b8_01_089
    emp8
    (merge8 (seg8 11 4 (bank8_1s28 fin)) emp8)

theorem done_b8_01_090 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,581] 7057011994614266787001394021455672227352979488547317960860600114942939021454918771504454377923283025657205280768280529991045523052947201814430030486014431100928 8 :=
  finish8 valid_b8_01_090 jobs_b8_01_090 ends_b8_01_090
    (ready8 (done_b8_01_073 fin) (ready8 (done_b8_01_070 fin) (ready8 (done_b8_01_072 fin) (ready8 (done_b8_01_074 fin) (ready8 (done_b8_01_071 fin) (ready8 (done_b8_01_075 fin) (ready8 (done_b8_01_069 fin) (ready8 (done_b8_01_076 fin) emp8))))))))
    (merge8 (seg8 75 1 (bank8_1s26 fin)) emp8)

theorem done_b8_01_091 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,340] 1093625430397474602991826702244518665261176562451533560505899769720328035402261411125923810730082304 8 :=
  finish8 valid_b8_01_091 jobs_b8_01_091 ends_b8_01_091
    (ready8 (done_b8_01_083 fin) (ready8 (done_b8_01_085 fin) (ready8 (done_b8_01_086 fin) (ready8 (done_b8_01_084 fin) emp8))))
    emp8

theorem done_b8_01_092 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262,337] 10936254278587389447000079569586173078656119892239314089908869003281643218283881024296731929024167936 8 :=
  finish8 valid_b8_01_092 jobs_b8_01_092 ends_b8_01_092
    (ready8 (done_b8_01_088 fin) (ready8 (done_b8_01_089 fin) emp8))
    emp8

theorem done_b8_01_093 (fin : Universal8 DoneAt finals) :
    Complete [896,608,536,262] 9893216061227660510286190460118818324310583954150895286030546296453280148072480081490502168880389377329515053402085810981163569574631154435678547395586366819759133322500931584 9 :=
  finish8 valid_b8_01_093 jobs_b8_01_093 ends_b8_01_093
    (ready8 (done_b8_01_090 fin) (ready8 (done_b8_01_091 fin) (ready8 (done_b8_01_092 fin) emp8)))
    emp8

end EightB
