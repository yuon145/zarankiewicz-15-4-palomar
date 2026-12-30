module
public import ScreenTargets24
public import Raw24Group0064
@[expose] public section

namespace Phase75
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

noncomputable def checks24Group0064 : List Reason24 := [
  .improve (word24% 2360612507945597005715989509702915) [0,1,2,3,4,5,7,6],
  .triple 5 100 101,
  .improve (word24% 2300002963622184787456928387695875) [0,1,2,3,4,5,7,6],
  .triple 3 82 83,
  .improve (word24% 2318943446223251105662884988323075) [0,1,2,3,4,5,7,6],
  .improve (word24% 2298740264782113699576531280987395) [0,1,2,3,4,5,7,6],
  .improve (word24% 2358955215718003702872968307148035) [0,1,2,3,4,5,7,6],
  .triple 40 100 108,
  .improve (word24% 2076110675542080017664016404448515) [0,1,2,3,4,5,7,6],
  .improve (word24% 2318391015480720004715211254138115) [0,1,2,3,4,5,7,6],
  .improve (word24% 2156765563951620756024381595452675) [0,1,2,3,4,5,7,6],
  .triple 24 82 90,
  .improve (word24% 2358718459685490373895393849640195) [0,1,2,3,4,5,7,6],
  .improve (word24% 2318312096803215561722686434968835) [0,1,2,3,4,5,7,6],
  .improve (word24% 2298108915362078155636332727633155) [0,1,2,3,4,5,7,6],
  .triple 3 82 83,
  .improve (word24% 2156686645274116313031856776283395) [0,1,2,3,4,5,7,6],
  .improve (word24% 2136483463832978906945503068947715) [0,1,2,3,4,5,7,6],
  .improve (word24% 2075873919509566688686441946940675) [0,1,2,3,4,5,7,6],
  .triple 5 100 101,
  .improve (word24% 2015264375186154470427380824933635) [0,1,2,3,4,5,7,6]
]

theorem checked24Group0064 : screenAt target24 raw24Group0064 checks24Group0064 = true := by decide +kernel

noncomputable def bundle24Group0064 : ScreenGroup24 target24 := ⟨raw24Group0064, checks24Group0064, checked24Group0064⟩

end
end Phase75
