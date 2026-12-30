module
public import Least21
public import Batch2100
public import Batch2101
public import Batch2102
public import Batch2103
public import Batch2104
public import Batch2105
public import Batch2106
public import Batch2107
public import Batch2108
public import Batch2109
public import Batch2110
public import Batch2111
public import Batch2112
public import Batch2113
public import Batch2114
public import Batch2115
public import Batch2116
public import Batch2117
public import Batch2118
public import Batch2119
public import Batch2120
public import Batch2121
public import Batch2122
public import Batch2123
public import Batch2124
public import Batch2125
public import Batch2126
public import Batch2127
public import Batch2128
public import Batch2129
public import Batch2130
public import Batch2131
public import Batch2132
public import Batch2133
public import Batch2134
public import Batch2135
public import Batch2136
public import Batch2137
public import Batch2138
public import Batch2139
public import Batch2140
public import Batch2141
public import Batch2142
public import Batch2143
public import Batch2144
public import Batch2145
public import Batch2146
public import Batch2147
public import Batch2148
public import Batch2149
public import Batch2150
public import Batch2151
public import Batch2152
public import Batch2153
public import Batch2154
public import Batch2155
public import Batch2156
public import Batch2157
public import Batch2158
public import Batch2159
public import Batch2160
public import Batch2161
public import Batch2162
public import Batch2163
public import Batch2164
public import Batch2165
public import Batch2166
public import Batch2167
public import Batch2168
public import Batch2169
public import Batch2170
public import Batch2171
public import Batch2172
public import Batch2173
@[expose] public section


namespace Exterior21
open Phase72
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
def parts21 : List (List (List Nat)) := [part21_00,part21_01,part21_02,part21_03,part21_04,part21_05,part21_06,part21_07,part21_08,part21_09,part21_10,part21_11,part21_12,part21_13,part21_14,part21_15,part21_16,part21_17,part21_18,part21_19,part21_20,part21_21,part21_22,part21_23,part21_24,part21_25,part21_26,part21_27,part21_28,part21_29,part21_30,part21_31,part21_32,part21_33,part21_34,part21_35,part21_36,part21_37,part21_38,part21_39,part21_40,part21_41,part21_42,part21_43,part21_44,part21_45,part21_46,part21_47,part21_48,part21_49,part21_50,part21_51,part21_52,part21_53,part21_54,part21_55,part21_56,part21_57,part21_58,part21_59,part21_60,part21_61,part21_62,part21_63,part21_64,part21_65,part21_66,part21_67,part21_68,part21_69,part21_70,part21_71,part21_72,part21_73]
theorem parts21_eq : parts21.flatten = least21 := by rfl
theorem parts21_done (w : List (List Nat)) (h : w ∈ parts21) :
    ∀ U ∈ w, fastFinish U = false := by
  simp only [parts21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done21_00
  · exact done21_01
  · exact done21_02
  · exact done21_03
  · exact done21_04
  · exact done21_05
  · exact done21_06
  · exact done21_07
  · exact done21_08
  · exact done21_09
  · exact done21_10
  · exact done21_11
  · exact done21_12
  · exact done21_13
  · exact done21_14
  · exact done21_15
  · exact done21_16
  · exact done21_17
  · exact done21_18
  · exact done21_19
  · exact done21_20
  · exact done21_21
  · exact done21_22
  · exact done21_23
  · exact done21_24
  · exact done21_25
  · exact done21_26
  · exact done21_27
  · exact done21_28
  · exact done21_29
  · exact done21_30
  · exact done21_31
  · exact done21_32
  · exact done21_33
  · exact done21_34
  · exact done21_35
  · exact done21_36
  · exact done21_37
  · exact done21_38
  · exact done21_39
  · exact done21_40
  · exact done21_41
  · exact done21_42
  · exact done21_43
  · exact done21_44
  · exact done21_45
  · exact done21_46
  · exact done21_47
  · exact done21_48
  · exact done21_49
  · exact done21_50
  · exact done21_51
  · exact done21_52
  · exact done21_53
  · exact done21_54
  · exact done21_55
  · exact done21_56
  · exact done21_57
  · exact done21_58
  · exact done21_59
  · exact done21_60
  · exact done21_61
  · exact done21_62
  · exact done21_63
  · exact done21_64
  · exact done21_65
  · exact done21_66
  · exact done21_67
  · exact done21_68
  · exact done21_69
  · exact done21_70
  · exact done21_71
  · exact done21_72
  · exact done21_73

theorem outside21 (U : List Nat) (h : U ∈ least21) : fastFinish U = false := by
  rw [← parts21_eq,List.mem_flatten] at h
  obtain ⟨w,hw,hu⟩ := h
  exact parts21_done w hw U hu
end Exterior21
#check @Exterior21.outside21
#print axioms Exterior21.outside21
