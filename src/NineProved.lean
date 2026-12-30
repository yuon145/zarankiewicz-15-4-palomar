module
public import NineTable
public import N9Leaf0000
public import N9Leaf0001
public import N9Leaf0002
public import N9Leaf0003
public import N9Leaf0004
public import N9Leaf0005
public import N9Leaf0006
public import N9Leaf0007
public import N9Leaf0008
public import N9Leaf0009
public import N9Leaf0010
public import N9Leaf0011
public import N9Leaf0012
public import N9Leaf0013
public import N9Leaf0014
public import N9Leaf0015
public import N9Leaf0016
public import N9Leaf0017
public import N9Leaf0018
public import N9Leaf0019
public import N9Leaf0020
public import N9Leaf0021
public import N9Leaf0022
public import N9Leaf0023
public import N9Leaf0024
public import N9Leaf0025
public import N9Leaf0026
public import N9Leaf0027
public import N9Leaf0028
public import N9Leaf0029
public import N9Leaf0030
public import N9Leaf0031
public import N9Leaf0032
public import N9Leaf0033
public import N9Leaf0034
public import N9Leaf0035
public import N9Leaf0036
public import N9Leaf0037
public import N9Leaf0038
public import N9Leaf0039
public import N9Leaf0040
public import N9Leaf0041
public import N9Leaf0042
public import N9Leaf0043
public import N9Leaf0044
public import N9Leaf0045
public import N9Leaf0046
public import N9Leaf0047
public import N9Leaf0048
public import N9Leaf0049
public import N9Leaf0050
public import N9Leaf0051
public import N9Leaf0052
public import N9Leaf0053
public import N9Leaf0054
public import N9Leaf0055
public import N9Leaf0056
public import N9Leaf0057
public import N9Leaf0058
public import N9Leaf0059
public import N9Leaf0060
public import N9Leaf0061
public import N9Leaf0062
public import N9Leaf0063
public import N9Leaf0064
public import N9Leaf0065
public import N9Leaf0066
public import N9Leaf0067
public import N9Leaf0068
public import N9Leaf0069
public import N9Leaf0070
public import N9Leaf0071
public import N9Leaf0072
public import N9Leaf0073
public import N9Leaf0074
public import N9Leaf0075
public import N9Leaf0076
public import N9Leaf0077
public import N9Leaf0078
public import N9Leaf0079
public import N9Leaf0080
public import N9Leaf0081
public import N9Leaf0082
public import N9Leaf0083
public import N9Leaf0084
public import N9Leaf0085
public import N9Leaf0086
public import N9Leaf0087
public import N9Leaf0088
public import N9Leaf0089
public import N9Leaf0090
public import N9Leaf0091
public import N9Leaf0092
public import N9Leaf0093
public import N9Leaf0094
public import N9Leaf0095
public import N9Leaf0096
public import N9Leaf0097
public import N9Leaf0098
public import N9Leaf0099
public import N9Leaf0100
public import N9Leaf0101
public import N9Leaf0102
public import N9Leaf0103
public import N9Leaf0104
public import N9Leaf0105
public import N9Leaf0106
public import N9Leaf0107
@[expose] public section


namespace Nine
namespace TerminalTable
open Leaves

def Interval (start stop : Nat) (f : Nat → List Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → ∃ p, proveBlock (f i) p = true

theorem interval_join {a b c : Nat} {f g : Nat → List Nat}
    (l : Interval a b f) (r : Interval b c g) :
    Interval a c (fun i => if i < b then f i else g i) := by
  intro i hi hk
  by_cases h : i < b
  · simp only [h,↓reduceIte]
    exact l i hi h
  · simp only [h,↓reduceIte]
    exact r i (Nat.le_of_not_lt h) hk

theorem interval_block (a b : Nat) (D : List (List Nat))
    {L : List (List Nat × Plan)}
    (proof : (L.all fun v => proveBlock v.1 v.2) = true)
    (rows : D = L.map Prod.fst) (len : D.length = b - a) :
    Interval a b (fun i => D.getD (i - a) []) := by
  intro i hi hk
  have hl : i - a < D.length := by omega
  have mem : D[i-a] ∈ L.map Prod.fst := by
    rw [← rows]
    exact List.getElem_mem hl
  obtain ⟨v,hv,he⟩ := List.mem_map.mp mem
  refine ⟨v.2,?_⟩
  change proveBlock (D[i-a]?.getD []) v.2 = true
  rw [List.getElem?_eq_getElem hl,Option.getD_some,← he]
  exact List.all_eq_true.mp proof v hv

theorem ok0000 : Interval 0 3 at0000 :=
  interval_block 0 3 rows0000 pass0000 rfl rfl

theorem ok0001 : Interval 3 5 at0001 :=
  interval_block 3 5 rows0001 pass0001 rfl rfl

theorem ok0002 : Interval 5 10 at0002 :=
  interval_block 5 10 rows0002 pass0002 rfl rfl

theorem ok0003 : Interval 10 26 at0003 :=
  interval_block 10 26 rows0003 pass0003 rfl rfl

theorem ok0004 : Interval 26 42 at0004 :=
  interval_block 26 42 rows0004 pass0004 rfl rfl

theorem ok0005 : Interval 42 49 at0005 :=
  interval_block 42 49 rows0005 pass0005 rfl rfl

theorem ok0006 : Interval 49 50 at0006 :=
  interval_block 49 50 rows0006 pass0006 rfl rfl

theorem ok0007 : Interval 50 51 at0007 :=
  interval_block 50 51 rows0007 pass0007 rfl rfl

theorem ok0008 : Interval 51 67 at0008 :=
  interval_block 51 67 rows0008 pass0008 rfl rfl

theorem ok0009 : Interval 67 83 at0009 :=
  interval_block 67 83 rows0009 pass0009 rfl rfl

theorem ok0010 : Interval 83 99 at0010 :=
  interval_block 83 99 rows0010 pass0010 rfl rfl

theorem ok0011 : Interval 99 115 at0011 :=
  interval_block 99 115 rows0011 pass0011 rfl rfl

theorem ok0012 : Interval 115 131 at0012 :=
  interval_block 115 131 rows0012 pass0012 rfl rfl

theorem ok0013 : Interval 131 147 at0013 :=
  interval_block 131 147 rows0013 pass0013 rfl rfl

theorem ok0014 : Interval 147 163 at0014 :=
  interval_block 147 163 rows0014 pass0014 rfl rfl

theorem ok0015 : Interval 163 179 at0015 :=
  interval_block 163 179 rows0015 pass0015 rfl rfl

theorem ok0016 : Interval 179 195 at0016 :=
  interval_block 179 195 rows0016 pass0016 rfl rfl

theorem ok0017 : Interval 195 211 at0017 :=
  interval_block 195 211 rows0017 pass0017 rfl rfl

theorem ok0018 : Interval 211 227 at0018 :=
  interval_block 211 227 rows0018 pass0018 rfl rfl

theorem ok0019 : Interval 227 243 at0019 :=
  interval_block 227 243 rows0019 pass0019 rfl rfl

theorem ok0020 : Interval 243 256 at0020 :=
  interval_block 243 256 rows0020 pass0020 rfl rfl

theorem ok0021 : Interval 256 263 at0021 :=
  interval_block 256 263 rows0021 pass0021 rfl rfl

theorem ok0022 : Interval 263 271 at0022 :=
  interval_block 263 271 rows0022 pass0022 rfl rfl

theorem ok0023 : Interval 271 281 at0023 :=
  interval_block 271 281 rows0023 pass0023 rfl rfl

theorem ok0024 : Interval 281 285 at0024 :=
  interval_block 281 285 rows0024 pass0024 rfl rfl

theorem ok0025 : Interval 285 301 at0025 :=
  interval_block 285 301 rows0025 pass0025 rfl rfl

theorem ok0026 : Interval 301 311 at0026 :=
  interval_block 301 311 rows0026 pass0026 rfl rfl

theorem ok0027 : Interval 311 318 at0027 :=
  interval_block 311 318 rows0027 pass0027 rfl rfl

theorem ok0028 : Interval 318 334 at0028 :=
  interval_block 318 334 rows0028 pass0028 rfl rfl

theorem ok0029 : Interval 334 350 at0029 :=
  interval_block 334 350 rows0029 pass0029 rfl rfl

theorem ok0030 : Interval 350 362 at0030 :=
  interval_block 350 362 rows0030 pass0030 rfl rfl

theorem ok0031 : Interval 362 378 at0031 :=
  interval_block 362 378 rows0031 pass0031 rfl rfl

theorem ok0032 : Interval 378 394 at0032 :=
  interval_block 378 394 rows0032 pass0032 rfl rfl

theorem ok0033 : Interval 394 410 at0033 :=
  interval_block 394 410 rows0033 pass0033 rfl rfl

theorem ok0034 : Interval 410 426 at0034 :=
  interval_block 410 426 rows0034 pass0034 rfl rfl

theorem ok0035 : Interval 426 442 at0035 :=
  interval_block 426 442 rows0035 pass0035 rfl rfl

theorem ok0036 : Interval 442 458 at0036 :=
  interval_block 442 458 rows0036 pass0036 rfl rfl

theorem ok0037 : Interval 458 474 at0037 :=
  interval_block 458 474 rows0037 pass0037 rfl rfl

theorem ok0038 : Interval 474 490 at0038 :=
  interval_block 474 490 rows0038 pass0038 rfl rfl

theorem ok0039 : Interval 490 506 at0039 :=
  interval_block 490 506 rows0039 pass0039 rfl rfl

theorem ok0040 : Interval 506 522 at0040 :=
  interval_block 506 522 rows0040 pass0040 rfl rfl

theorem ok0041 : Interval 522 538 at0041 :=
  interval_block 522 538 rows0041 pass0041 rfl rfl

theorem ok0042 : Interval 538 554 at0042 :=
  interval_block 538 554 rows0042 pass0042 rfl rfl

theorem ok0043 : Interval 554 570 at0043 :=
  interval_block 554 570 rows0043 pass0043 rfl rfl

theorem ok0044 : Interval 570 586 at0044 :=
  interval_block 570 586 rows0044 pass0044 rfl rfl

theorem ok0045 : Interval 586 602 at0045 :=
  interval_block 586 602 rows0045 pass0045 rfl rfl

theorem ok0046 : Interval 602 618 at0046 :=
  interval_block 602 618 rows0046 pass0046 rfl rfl

theorem ok0047 : Interval 618 634 at0047 :=
  interval_block 618 634 rows0047 pass0047 rfl rfl

theorem ok0048 : Interval 634 650 at0048 :=
  interval_block 634 650 rows0048 pass0048 rfl rfl

theorem ok0049 : Interval 650 666 at0049 :=
  interval_block 650 666 rows0049 pass0049 rfl rfl

theorem ok0050 : Interval 666 682 at0050 :=
  interval_block 666 682 rows0050 pass0050 rfl rfl

theorem ok0051 : Interval 682 698 at0051 :=
  interval_block 682 698 rows0051 pass0051 rfl rfl

theorem ok0052 : Interval 698 714 at0052 :=
  interval_block 698 714 rows0052 pass0052 rfl rfl

theorem ok0053 : Interval 714 730 at0053 :=
  interval_block 714 730 rows0053 pass0053 rfl rfl

theorem ok0054 : Interval 730 746 at0054 :=
  interval_block 730 746 rows0054 pass0054 rfl rfl

theorem ok0055 : Interval 746 762 at0055 :=
  interval_block 746 762 rows0055 pass0055 rfl rfl

theorem ok0056 : Interval 762 778 at0056 :=
  interval_block 762 778 rows0056 pass0056 rfl rfl

theorem ok0057 : Interval 778 794 at0057 :=
  interval_block 778 794 rows0057 pass0057 rfl rfl

theorem ok0058 : Interval 794 810 at0058 :=
  interval_block 794 810 rows0058 pass0058 rfl rfl

theorem ok0059 : Interval 810 826 at0059 :=
  interval_block 810 826 rows0059 pass0059 rfl rfl

theorem ok0060 : Interval 826 842 at0060 :=
  interval_block 826 842 rows0060 pass0060 rfl rfl

theorem ok0061 : Interval 842 858 at0061 :=
  interval_block 842 858 rows0061 pass0061 rfl rfl

theorem ok0062 : Interval 858 874 at0062 :=
  interval_block 858 874 rows0062 pass0062 rfl rfl

theorem ok0063 : Interval 874 890 at0063 :=
  interval_block 874 890 rows0063 pass0063 rfl rfl

theorem ok0064 : Interval 890 906 at0064 :=
  interval_block 890 906 rows0064 pass0064 rfl rfl

theorem ok0065 : Interval 906 922 at0065 :=
  interval_block 906 922 rows0065 pass0065 rfl rfl

theorem ok0066 : Interval 922 938 at0066 :=
  interval_block 922 938 rows0066 pass0066 rfl rfl

theorem ok0067 : Interval 938 954 at0067 :=
  interval_block 938 954 rows0067 pass0067 rfl rfl

theorem ok0068 : Interval 954 970 at0068 :=
  interval_block 954 970 rows0068 pass0068 rfl rfl

theorem ok0069 : Interval 970 986 at0069 :=
  interval_block 970 986 rows0069 pass0069 rfl rfl

theorem ok0070 : Interval 986 1002 at0070 :=
  interval_block 986 1002 rows0070 pass0070 rfl rfl

theorem ok0071 : Interval 1002 1018 at0071 :=
  interval_block 1002 1018 rows0071 pass0071 rfl rfl

theorem ok0072 : Interval 1018 1034 at0072 :=
  interval_block 1018 1034 rows0072 pass0072 rfl rfl

theorem ok0073 : Interval 1034 1050 at0073 :=
  interval_block 1034 1050 rows0073 pass0073 rfl rfl

theorem ok0074 : Interval 1050 1066 at0074 :=
  interval_block 1050 1066 rows0074 pass0074 rfl rfl

theorem ok0075 : Interval 1066 1082 at0075 :=
  interval_block 1066 1082 rows0075 pass0075 rfl rfl

theorem ok0076 : Interval 1082 1098 at0076 :=
  interval_block 1082 1098 rows0076 pass0076 rfl rfl

theorem ok0077 : Interval 1098 1111 at0077 :=
  interval_block 1098 1111 rows0077 pass0077 rfl rfl

theorem ok0078 : Interval 1111 1124 at0078 :=
  interval_block 1111 1124 rows0078 pass0078 rfl rfl

theorem ok0079 : Interval 1124 1140 at0079 :=
  interval_block 1124 1140 rows0079 pass0079 rfl rfl

theorem ok0080 : Interval 1140 1156 at0080 :=
  interval_block 1140 1156 rows0080 pass0080 rfl rfl

theorem ok0081 : Interval 1156 1172 at0081 :=
  interval_block 1156 1172 rows0081 pass0081 rfl rfl

theorem ok0082 : Interval 1172 1188 at0082 :=
  interval_block 1172 1188 rows0082 pass0082 rfl rfl

theorem ok0083 : Interval 1188 1204 at0083 :=
  interval_block 1188 1204 rows0083 pass0083 rfl rfl

theorem ok0084 : Interval 1204 1220 at0084 :=
  interval_block 1204 1220 rows0084 pass0084 rfl rfl

theorem ok0085 : Interval 1220 1236 at0085 :=
  interval_block 1220 1236 rows0085 pass0085 rfl rfl

theorem ok0086 : Interval 1236 1252 at0086 :=
  interval_block 1236 1252 rows0086 pass0086 rfl rfl

theorem ok0087 : Interval 1252 1268 at0087 :=
  interval_block 1252 1268 rows0087 pass0087 rfl rfl

theorem ok0088 : Interval 1268 1284 at0088 :=
  interval_block 1268 1284 rows0088 pass0088 rfl rfl

theorem ok0089 : Interval 1284 1300 at0089 :=
  interval_block 1284 1300 rows0089 pass0089 rfl rfl

theorem ok0090 : Interval 1300 1316 at0090 :=
  interval_block 1300 1316 rows0090 pass0090 rfl rfl

theorem ok0091 : Interval 1316 1332 at0091 :=
  interval_block 1316 1332 rows0091 pass0091 rfl rfl

theorem ok0092 : Interval 1332 1348 at0092 :=
  interval_block 1332 1348 rows0092 pass0092 rfl rfl

theorem ok0093 : Interval 1348 1364 at0093 :=
  interval_block 1348 1364 rows0093 pass0093 rfl rfl

theorem ok0094 : Interval 1364 1380 at0094 :=
  interval_block 1364 1380 rows0094 pass0094 rfl rfl

theorem ok0095 : Interval 1380 1396 at0095 :=
  interval_block 1380 1396 rows0095 pass0095 rfl rfl

theorem ok0096 : Interval 1396 1412 at0096 :=
  interval_block 1396 1412 rows0096 pass0096 rfl rfl

theorem ok0097 : Interval 1412 1428 at0097 :=
  interval_block 1412 1428 rows0097 pass0097 rfl rfl

theorem ok0098 : Interval 1428 1444 at0098 :=
  interval_block 1428 1444 rows0098 pass0098 rfl rfl

theorem ok0099 : Interval 1444 1460 at0099 :=
  interval_block 1444 1460 rows0099 pass0099 rfl rfl

theorem ok0100 : Interval 1460 1476 at0100 :=
  interval_block 1460 1476 rows0100 pass0100 rfl rfl

theorem ok0101 : Interval 1476 1492 at0101 :=
  interval_block 1476 1492 rows0101 pass0101 rfl rfl

theorem ok0102 : Interval 1492 1508 at0102 :=
  interval_block 1492 1508 rows0102 pass0102 rfl rfl

theorem ok0103 : Interval 1508 1524 at0103 :=
  interval_block 1508 1524 rows0103 pass0103 rfl rfl

theorem ok0104 : Interval 1524 1537 at0104 :=
  interval_block 1524 1537 rows0104 pass0104 rfl rfl

theorem ok0105 : Interval 1537 1553 at0105 :=
  interval_block 1537 1553 rows0105 pass0105 rfl rfl

theorem ok0106 : Interval 1553 1567 at0106 :=
  interval_block 1553 1567 rows0106 pass0106 rfl rfl

theorem ok0107 : Interval 1567 1573 at0107 :=
  interval_block 1567 1573 rows0107 pass0107 rfl rfl

theorem ok_span3_10 : Interval 3 10 span3_10 := interval_join ok0001 ok0002
theorem ok_span0_10 : Interval 0 10 span0_10 := interval_join ok0000 ok_span3_10
theorem ok_span26_49 : Interval 26 49 span26_49 := interval_join ok0004 ok0005
theorem ok_span10_49 : Interval 10 49 span10_49 := interval_join ok0003 ok_span26_49
theorem ok_span0_49 : Interval 0 49 span0_49 := interval_join ok_span0_10 ok_span10_49
theorem ok_span50_67 : Interval 50 67 span50_67 := interval_join ok0007 ok0008
theorem ok_span49_67 : Interval 49 67 span49_67 := interval_join ok0006 ok_span50_67
theorem ok_span67_99 : Interval 67 99 span67_99 := interval_join ok0009 ok0010
theorem ok_span99_131 : Interval 99 131 span99_131 := interval_join ok0011 ok0012
theorem ok_span67_131 : Interval 67 131 span67_131 := interval_join ok_span67_99 ok_span99_131
theorem ok_span49_131 : Interval 49 131 span49_131 := interval_join ok_span49_67 ok_span67_131
theorem ok_span0_131 : Interval 0 131 span0_131 := interval_join ok_span0_49 ok_span49_131
theorem ok_span147_179 : Interval 147 179 span147_179 := interval_join ok0014 ok0015
theorem ok_span131_179 : Interval 131 179 span131_179 := interval_join ok0013 ok_span147_179
theorem ok_span179_211 : Interval 179 211 span179_211 := interval_join ok0016 ok0017
theorem ok_span211_243 : Interval 211 243 span211_243 := interval_join ok0018 ok0019
theorem ok_span179_243 : Interval 179 243 span179_243 := interval_join ok_span179_211 ok_span211_243
theorem ok_span131_243 : Interval 131 243 span131_243 := interval_join ok_span131_179 ok_span179_243
theorem ok_span256_271 : Interval 256 271 span256_271 := interval_join ok0021 ok0022
theorem ok_span243_271 : Interval 243 271 span243_271 := interval_join ok0020 ok_span256_271
theorem ok_span271_285 : Interval 271 285 span271_285 := interval_join ok0023 ok0024
theorem ok_span285_311 : Interval 285 311 span285_311 := interval_join ok0025 ok0026
theorem ok_span271_311 : Interval 271 311 span271_311 := interval_join ok_span271_285 ok_span285_311
theorem ok_span243_311 : Interval 243 311 span243_311 := interval_join ok_span243_271 ok_span271_311
theorem ok_span131_311 : Interval 131 311 span131_311 := interval_join ok_span131_243 ok_span243_311
theorem ok_span0_311 : Interval 0 311 span0_311 := interval_join ok_span0_131 ok_span131_311
theorem ok_span318_350 : Interval 318 350 span318_350 := interval_join ok0028 ok0029
theorem ok_span311_350 : Interval 311 350 span311_350 := interval_join ok0027 ok_span318_350
theorem ok_span362_394 : Interval 362 394 span362_394 := interval_join ok0031 ok0032
theorem ok_span350_394 : Interval 350 394 span350_394 := interval_join ok0030 ok_span362_394
theorem ok_span311_394 : Interval 311 394 span311_394 := interval_join ok_span311_350 ok_span350_394
theorem ok_span410_442 : Interval 410 442 span410_442 := interval_join ok0034 ok0035
theorem ok_span394_442 : Interval 394 442 span394_442 := interval_join ok0033 ok_span410_442
theorem ok_span442_474 : Interval 442 474 span442_474 := interval_join ok0036 ok0037
theorem ok_span474_506 : Interval 474 506 span474_506 := interval_join ok0038 ok0039
theorem ok_span442_506 : Interval 442 506 span442_506 := interval_join ok_span442_474 ok_span474_506
theorem ok_span394_506 : Interval 394 506 span394_506 := interval_join ok_span394_442 ok_span442_506
theorem ok_span311_506 : Interval 311 506 span311_506 := interval_join ok_span311_394 ok_span394_506
theorem ok_span522_554 : Interval 522 554 span522_554 := interval_join ok0041 ok0042
theorem ok_span506_554 : Interval 506 554 span506_554 := interval_join ok0040 ok_span522_554
theorem ok_span554_586 : Interval 554 586 span554_586 := interval_join ok0043 ok0044
theorem ok_span586_618 : Interval 586 618 span586_618 := interval_join ok0045 ok0046
theorem ok_span554_618 : Interval 554 618 span554_618 := interval_join ok_span554_586 ok_span586_618
theorem ok_span506_618 : Interval 506 618 span506_618 := interval_join ok_span506_554 ok_span554_618
theorem ok_span634_666 : Interval 634 666 span634_666 := interval_join ok0048 ok0049
theorem ok_span618_666 : Interval 618 666 span618_666 := interval_join ok0047 ok_span634_666
theorem ok_span666_698 : Interval 666 698 span666_698 := interval_join ok0050 ok0051
theorem ok_span698_730 : Interval 698 730 span698_730 := interval_join ok0052 ok0053
theorem ok_span666_730 : Interval 666 730 span666_730 := interval_join ok_span666_698 ok_span698_730
theorem ok_span618_730 : Interval 618 730 span618_730 := interval_join ok_span618_666 ok_span666_730
theorem ok_span506_730 : Interval 506 730 span506_730 := interval_join ok_span506_618 ok_span618_730
theorem ok_span311_730 : Interval 311 730 span311_730 := interval_join ok_span311_506 ok_span506_730
theorem ok_span0_730 : Interval 0 730 span0_730 := interval_join ok_span0_311 ok_span311_730
theorem ok_span746_778 : Interval 746 778 span746_778 := interval_join ok0055 ok0056
theorem ok_span730_778 : Interval 730 778 span730_778 := interval_join ok0054 ok_span746_778
theorem ok_span794_826 : Interval 794 826 span794_826 := interval_join ok0058 ok0059
theorem ok_span778_826 : Interval 778 826 span778_826 := interval_join ok0057 ok_span794_826
theorem ok_span730_826 : Interval 730 826 span730_826 := interval_join ok_span730_778 ok_span778_826
theorem ok_span842_874 : Interval 842 874 span842_874 := interval_join ok0061 ok0062
theorem ok_span826_874 : Interval 826 874 span826_874 := interval_join ok0060 ok_span842_874
theorem ok_span874_906 : Interval 874 906 span874_906 := interval_join ok0063 ok0064
theorem ok_span906_938 : Interval 906 938 span906_938 := interval_join ok0065 ok0066
theorem ok_span874_938 : Interval 874 938 span874_938 := interval_join ok_span874_906 ok_span906_938
theorem ok_span826_938 : Interval 826 938 span826_938 := interval_join ok_span826_874 ok_span874_938
theorem ok_span730_938 : Interval 730 938 span730_938 := interval_join ok_span730_826 ok_span826_938
theorem ok_span954_986 : Interval 954 986 span954_986 := interval_join ok0068 ok0069
theorem ok_span938_986 : Interval 938 986 span938_986 := interval_join ok0067 ok_span954_986
theorem ok_span986_1018 : Interval 986 1018 span986_1018 := interval_join ok0070 ok0071
theorem ok_span1018_1050 : Interval 1018 1050 span1018_1050 := interval_join ok0072 ok0073
theorem ok_span986_1050 : Interval 986 1050 span986_1050 := interval_join ok_span986_1018 ok_span1018_1050
theorem ok_span938_1050 : Interval 938 1050 span938_1050 := interval_join ok_span938_986 ok_span986_1050
theorem ok_span1066_1098 : Interval 1066 1098 span1066_1098 := interval_join ok0075 ok0076
theorem ok_span1050_1098 : Interval 1050 1098 span1050_1098 := interval_join ok0074 ok_span1066_1098
theorem ok_span1098_1124 : Interval 1098 1124 span1098_1124 := interval_join ok0077 ok0078
theorem ok_span1124_1156 : Interval 1124 1156 span1124_1156 := interval_join ok0079 ok0080
theorem ok_span1098_1156 : Interval 1098 1156 span1098_1156 := interval_join ok_span1098_1124 ok_span1124_1156
theorem ok_span1050_1156 : Interval 1050 1156 span1050_1156 := interval_join ok_span1050_1098 ok_span1098_1156
theorem ok_span938_1156 : Interval 938 1156 span938_1156 := interval_join ok_span938_1050 ok_span1050_1156
theorem ok_span730_1156 : Interval 730 1156 span730_1156 := interval_join ok_span730_938 ok_span938_1156
theorem ok_span1172_1204 : Interval 1172 1204 span1172_1204 := interval_join ok0082 ok0083
theorem ok_span1156_1204 : Interval 1156 1204 span1156_1204 := interval_join ok0081 ok_span1172_1204
theorem ok_span1220_1252 : Interval 1220 1252 span1220_1252 := interval_join ok0085 ok0086
theorem ok_span1204_1252 : Interval 1204 1252 span1204_1252 := interval_join ok0084 ok_span1220_1252
theorem ok_span1156_1252 : Interval 1156 1252 span1156_1252 := interval_join ok_span1156_1204 ok_span1204_1252
theorem ok_span1268_1300 : Interval 1268 1300 span1268_1300 := interval_join ok0088 ok0089
theorem ok_span1252_1300 : Interval 1252 1300 span1252_1300 := interval_join ok0087 ok_span1268_1300
theorem ok_span1300_1332 : Interval 1300 1332 span1300_1332 := interval_join ok0090 ok0091
theorem ok_span1332_1364 : Interval 1332 1364 span1332_1364 := interval_join ok0092 ok0093
theorem ok_span1300_1364 : Interval 1300 1364 span1300_1364 := interval_join ok_span1300_1332 ok_span1332_1364
theorem ok_span1252_1364 : Interval 1252 1364 span1252_1364 := interval_join ok_span1252_1300 ok_span1300_1364
theorem ok_span1156_1364 : Interval 1156 1364 span1156_1364 := interval_join ok_span1156_1252 ok_span1252_1364
theorem ok_span1380_1412 : Interval 1380 1412 span1380_1412 := interval_join ok0095 ok0096
theorem ok_span1364_1412 : Interval 1364 1412 span1364_1412 := interval_join ok0094 ok_span1380_1412
theorem ok_span1412_1444 : Interval 1412 1444 span1412_1444 := interval_join ok0097 ok0098
theorem ok_span1444_1476 : Interval 1444 1476 span1444_1476 := interval_join ok0099 ok0100
theorem ok_span1412_1476 : Interval 1412 1476 span1412_1476 := interval_join ok_span1412_1444 ok_span1444_1476
theorem ok_span1364_1476 : Interval 1364 1476 span1364_1476 := interval_join ok_span1364_1412 ok_span1412_1476
theorem ok_span1492_1524 : Interval 1492 1524 span1492_1524 := interval_join ok0102 ok0103
theorem ok_span1476_1524 : Interval 1476 1524 span1476_1524 := interval_join ok0101 ok_span1492_1524
theorem ok_span1524_1553 : Interval 1524 1553 span1524_1553 := interval_join ok0104 ok0105
theorem ok_span1553_1573 : Interval 1553 1573 span1553_1573 := interval_join ok0106 ok0107
theorem ok_span1524_1573 : Interval 1524 1573 span1524_1573 := interval_join ok_span1524_1553 ok_span1553_1573
theorem ok_span1476_1573 : Interval 1476 1573 span1476_1573 := interval_join ok_span1476_1524 ok_span1524_1573
theorem ok_span1364_1573 : Interval 1364 1573 span1364_1573 := interval_join ok_span1364_1476 ok_span1476_1573
theorem ok_span1156_1573 : Interval 1156 1573 span1156_1573 := interval_join ok_span1156_1364 ok_span1364_1573
theorem ok_span730_1573 : Interval 730 1573 span730_1573 := interval_join ok_span730_1156 ok_span1156_1573
theorem ok_span0_1573 : Interval 0 1573 span0_1573 := interval_join ok_span0_730 ok_span730_1573

end TerminalTable

theorem proved_terminal (i : Nat) (h : i < 1573) :
    ∃ p, proveBlock (terminal i) p = true :=
  TerminalTable.ok_span0_1573 i (Nat.zero_le i) h

end Nine
#print axioms Nine.proved_terminal
