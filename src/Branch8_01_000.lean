module
public import GraphDefs8
public import Dataterminal1s0
@[expose] public section

namespace EightB
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def b8_01_000 : Tree8 := .step [(209,.step [(204,.step [(180,.step [(169,.step [] []),
(163,.step [] [])] []),
(178,.step [(169,.step [] [])] []),
(169,.step [(163,.step [] [])] []),
(163,.step [] [])] []),
(202,.step [(180,.step [(169,.step [] []),
(163,.step [] []),
(141,.step [] [])] []),
(178,.step [(169,.step [] []),
(141,.step [] [])] []),
(169,.step [] []),
(163,.step [(141,.step [] [])] []),
(141,.step [] [])] []),
(180,.step [(169,.step [(163,.step [] [])] []),
(163,.step [(141,.step [] [])] []),
(141,.step [] [])] []),
(178,.step [(169,.step [] []),
(141,.step [] [])] []),
(169,.step [(163,.step [] [])] []),
(163,.step [(141,.step [] [])] [])] [(221,209)]),
(204,.step [(195,.step [(180,.step [(169,.step [] [])] []),
(178,.step [(169,.step [] []),
(149,.step [] [])] []),
(169,.step [(149,.step [] [])] []),
(149,.step [] [])] []),
(180,.step [(169,.step [(163,.step [] [])] []),
(163,.step [] [])] []),
(178,.step [(169,.step [(149,.step [] [])] []),
(149,.step [] [])] []),
(169,.step [(163,.step [(149,.step [] [])] []),
(149,.step [] [])] []),
(163,.step [(149,.step [] [])] [])] [(221,204)]),
(202,.step [(180,.step [(169,.step [] []),
(163,.step [(141,.step [] [])] []),
(141,.step [] [])] []),
(178,.step [(169,.step [(149,.step [] [])] []),
(149,.step [] []),
(141,.step [] [])] []),
(169,.step [(149,.step [] [])] []),
(163,.step [(149,.step [] []),
(141,.step [] [])] [])] [(669,536)]),
(195,.step [(180,.step [(169,.step [] []),
(141,.step [] [])] []),
(178,.step [(169,.step [(149,.step [] [])] []),
(149,.step [] []),
(141,.step [] [])] []),
(169,.step [(149,.step [] [])] [])] [(669,536)]),
(180,.step [(169,.step [(163,.step [] [])] []),
(163,.step [(141,.step [] [])] [])] [(189,180)]),
(178,.step [(169,.step [(149,.step [] [])] [])] [(669,536)]),
(169,.step [(163,.step [(149,.step [] [])] [])] [(189,169)])] [(669,536),(423,262)]

theorem valid_b8_01_000 : check8 12 [896,608,536,262,581,531,340,329,305,300] 854941258276045327684619101409080134345874707738475101687906304 3 b8_01_000 = true := by
  decide +kernel

theorem jobs_b8_01_000 : tasks8 12 b8_01_000 = [] := by
  decide +kernel

theorem ends_b8_01_000 : leaves8 12 [896,608,536,262,581,531,340,329,305,300] 3 b8_01_000 = ((terminal1s0.drop 0).take 68 ++ []) := by
  decide +kernel

end EightB
