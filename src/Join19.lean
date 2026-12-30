module
public import JoinPart0
public import JoinPart1
public import JoinPart2
public import JoinPart3
public import JoinPart4
public import JoinPart5
public import JoinPart6
public import JoinPart7
public import JoinPart8
@[expose] public section

namespace Phase74
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
theorem seen19 : generated19 = live444 := by
  have split : side6 = group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 := by rfl
  unfold generated19 tagged19
  rw [split,List.map_append,List.map_append,List.map_append,List.map_append,List.map_append,List.map_append,List.map_append,List.map_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,List.flatMap_append,shard0,shard1,shard2,shard3,shard4,shard5,shard6,shard7,shard8]
  rfl
theorem card19 : side6.length = 54 ∧ side7.length = 54 ∧ side67.length = 21 := by decide +kernel
end Phase74
#print axioms Phase74.seen19
