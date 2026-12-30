module
public import Fifth73
@[expose] public section

namespace Phase73
open Phase72 Review72

def fourthRows : List (List Nat) :=
  (((frontier 11 3 root).filter (fun x => five.contains x.rows)).flatMap (children 10)).map Node.rows

def keep72 : List (List Nat) :=
  fourthRows.filter fun p => !cuts4.contains p

def keep73 : List (List Nat) :=
  keep72.filter fun p => !cuts73.contains p

def fromOthers : List (List Nat) :=
  keep72.filter fun p => p.take 3 != [3,5,25]

def reference4 : List (List Nat) :=
  [[3,5,24,40],
   [3,5,24,41],
   [3,5,24,42],
   [3,5,24,44],
   [3,5,24,56],
   [3,5,24,96],
   [3,5,24,97],
   [3,5,24,98],
   [3,5,24,100],
   [3,5,24,104],
   [3,5,24,224],
   [3,5,25,41],
   [3,5,25,42],
   [3,5,25,44],
   [3,5,25,56],
   [3,5,25,97],
   [3,5,25,98],
   [3,5,25,100],
   [3,5,25,104],
   [3,5,25,224],
   [3,12,19,28],
   [3,12,19,37],
   [3,12,19,44],
   [3,12,19,52],
   [3,12,19,97],
   [3,12,19,100],
   [3,12,19,112],
   [3,12,19,224],
   [3,12,21,26],
   [3,12,21,35],
   [3,12,21,37],
   [3,12,21,38],
   [3,12,21,41],
   [3,12,21,42],
   [3,12,21,44],
   [3,12,21,49],
   [3,12,21,50],
   [3,12,21,52],
   [3,12,21,56],
   [3,12,21,97],
   [3,12,21,98],
   [3,12,21,100],
   [3,12,21,104],
   [3,12,21,112],
   [3,12,21,224],
   [3,12,48,21],
   [3,12,48,65],
   [3,12,48,67],
   [3,12,48,68],
   [3,12,48,69],
   [3,12,48,76],
   [3,12,48,80],
   [3,12,48,81],
   [3,12,48,84],
   [3,12,48,112],
   [3,12,48,192],
   [3,12,48,193],
   [3,12,48,196],
   [3,12,48,208]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem reference_eq : fourthRows = reference4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem census :
    fourthRows.length = 59 ∧ fourthRows.Nodup ∧ keep72.length = 39 ∧
    keep73.length = 33 ∧ fromOthers.length = 32 ∧
    (actual41.map Node.rows).length = 20 ∧ (actual41.map Node.rows).Nodup ∧
    ((actual41.map Node.rows).filter (fun p => p != [3,5,25,41,50])).length = 19 := by
  unfold fromOthers keep73 keep72
  rw [actual41_rows,reference_eq]
  decide +kernel

end Phase73
