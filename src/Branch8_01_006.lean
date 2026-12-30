module
public import GraphDefs8
public import Dataterminal1s3
public import Dataterminal1s4
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def b8_01_006 : Tree8 := .step [(209,.step [(204,.step [(180,.step [(169,.step [(163,.step [] [])] []),
(163,.step [] [])] []),
(178,.step [(169,.step [] [])] []),
(169,.step [(163,.step [] [])] [])] [(243,209)]),
(202,.step [(180,.step [(169,.step [] []),
(163,.step [(141,.step [] [])] []),
(141,.step [] [])] []),
(178,.step [(169,.step [] []),
(141,.step [] [])] []),
(169,.step [] []),
(163,.step [(141,.step [] [])] [])] [(207,202)]),
(180,.step [(169,.step [(163,.step [] [])] []),
(163,.step [(141,.step [] [])] [])] [(189,180)])] [(243,209),(429,300)]),
(204,.step [(195,.step [(180,.step [(169,.step [] [])] []),
(178,.step [(169,.step [(149,.step [] [])] []),
(149,.step [] [])] []),
(169,.step [(149,.step [] [])] [])] [(215,195)]),
(180,.step [(169,.step [(163,.step [] [])] [])] [(183,180)]),
(178,.step [(169,.step [(149,.step [] [])] [])] [(183,178)]),
(169,.step [(163,.step [(149,.step [] [])] [])] [(189,169)])] [(221,204),(423,262)]),
(202,.step [(201,.step [(180,.step [] []),
(178,.step [(149,.step [] [])] [])] [(221,201)]),
(195,.step [(180,.step [] []),
(178,.step [(149,.step [] [])] [])] [(215,195)]),
(180,.step [(169,.step [] []),
(163,.step [(141,.step [] [])] [])] [(189,180)]),
(178,.step [(169,.step [(149,.step [] [])] [])] [(669,536)])] [(235,202),(669,536)]),
(201,.step [(195,.step [(180,.step [] []),
(178,.step [(149,.step [] [])] [])] [(215,195)])] [(435,305),(437,305)]),
(195,.step [(180,.step [] [(189,180)]),
(178,.step [(169,.step [(149,.step [] [])] [])] [(669,536)])] [(429,300),(215,195)])] [(429,300),(435,305),(437,305)]

theorem valid_b8_01_006 : check8 12 [896,608,536,262,581,531,340,305,300] 858155134364563308235703025593762459550919113726040687358509056 4 b8_01_006 = true := by
  decide +kernel

theorem jobs_b8_01_006 : tasks8 12 b8_01_006 = [] := by
  decide +kernel

theorem ends_b8_01_006 : leaves8 12 [896,608,536,262,581,531,340,305,300] 4 b8_01_006 = ((terminal1s3.drop 87).take 13 ++ ((terminal1s4.drop 0).take 15 ++ [])) := by
  decide +kernel

end EightB
