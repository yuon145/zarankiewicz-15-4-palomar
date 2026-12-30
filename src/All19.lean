module
public import Lists19
public import QuickProof
public import QuickCert00
public import QuickCert01
public import QuickCert02
public import QuickCert03
public import QuickCert04
public import QuickCert05
public import QuickCert06
public import QuickCert07
public import QuickCert08
public import QuickCert09
public import QuickCert10
public import QuickCert11
public import QuickCert12
public import QuickCert13
public import QuickCert14
public import QuickCert15
public import QuickCert16
public import QuickCert17
public import QuickCert18
public import QuickCert19
public import QuickCert20
public import QuickCert21
public import QuickCert22
public import QuickCert23
public import QuickCert24
public import QuickCert25
public import QuickCert26
public import QuickCert27
public import QuickCert28
public import QuickCert29
public import QuickCert30
public import QuickCert31
public import QuickCert32
public import QuickCert33
public import QuickCert34
public import QuickCert35
public import QuickCert36
public import QuickCert37
public import QuickCert38
public import QuickCert39
public import QuickCert40
public import QuickCert41
public import QuickCert42
public import QuickCert43
public import QuickCert44
public import QuickCert45
public import QuickCert46
public import QuickCert47
public import QuickCert48
public import QuickCert49
public import QuickCert50
public import QuickCert51
public import QuickCert52
public import QuickCert53
public import QuickCert54
public import QuickCert55
public import QuickCert56
public import QuickCert57
public import QuickCert58
public import QuickCert59
public import QuickCert60
public import QuickCert61
public import QuickCert62
public import QuickCert63
public import QuickCert64
public import QuickCert65
public import QuickCert66
public import QuickCert67
public import QuickCert68
public import QuickCert69
public import QuickCert70
public import QuickCert71
public import QuickCert72
public import QuickCert73
public import QuickCert74
public import QuickCert75
public import QuickCert76
public import QuickCert77
public import QuickCert78
public import QuickCert79
public import QuickCert80
public import QuickCert81
public import QuickCert82
public import QuickCert83
public import QuickCert84
public import QuickCert85
public import QuickCert86
@[expose] public section

namespace Phase74
open Phase72 Quick74
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
theorem outside19 (U : List Nat) (h : U ∈ listed19) : fastFinish U = false := by
  change U ∈ [word00,word01,word02,word03,word04,word05,word06,word07,word08,word09,word10,word11,word12,word13,word14,word15,word16,word17,word18,word19,word20,word21,word22,word23,word24,word25,word26,word27,word28,word29,word30,word31,word32,word33,word34,word35,word36,word37,word38,word39,word40,word41,word42,word43,word44,word45,word46,word47,word48,word49,word50,word51,word52,word53,word54,word55,word56,word57,word58,word59,word60,word61,word62,word63,word64,word65,word66,word67,word68,word69,word70,word71,word72,word73,word74,word75,word76,word77,word78,word79,word80,word81,word82,word83,word84,word85,word86] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Quick74.sound _ _ _ _ cert00
  · exact Quick74.sound _ _ _ _ cert01
  · exact Quick74.sound _ _ _ _ cert02
  · exact Quick74.sound _ _ _ _ cert03
  · exact Quick74.sound _ _ _ _ cert04
  · exact Quick74.sound _ _ _ _ cert05
  · exact Quick74.sound _ _ _ _ cert06
  · exact Quick74.sound _ _ _ _ cert07
  · exact Quick74.sound _ _ _ _ cert08
  · exact Quick74.sound _ _ _ _ cert09
  · exact Quick74.sound _ _ _ _ cert10
  · exact Quick74.sound _ _ _ _ cert11
  · exact Quick74.sound _ _ _ _ cert12
  · exact Quick74.sound _ _ _ _ cert13
  · exact Quick74.sound _ _ _ _ cert14
  · exact Quick74.sound _ _ _ _ cert15
  · exact Quick74.sound _ _ _ _ cert16
  · exact Quick74.sound _ _ _ _ cert17
  · exact Quick74.sound _ _ _ _ cert18
  · exact Quick74.sound _ _ _ _ cert19
  · exact Quick74.sound _ _ _ _ cert20
  · exact Quick74.sound _ _ _ _ cert21
  · exact Quick74.sound _ _ _ _ cert22
  · exact Quick74.sound _ _ _ _ cert23
  · exact Quick74.sound _ _ _ _ cert24
  · exact Quick74.sound _ _ _ _ cert25
  · exact Quick74.sound _ _ _ _ cert26
  · exact Quick74.sound _ _ _ _ cert27
  · exact Quick74.sound _ _ _ _ cert28
  · exact Quick74.sound _ _ _ _ cert29
  · exact Quick74.sound _ _ _ _ cert30
  · exact Quick74.sound _ _ _ _ cert31
  · exact Quick74.sound _ _ _ _ cert32
  · exact Quick74.sound _ _ _ _ cert33
  · exact Quick74.sound _ _ _ _ cert34
  · exact Quick74.sound _ _ _ _ cert35
  · exact Quick74.sound _ _ _ _ cert36
  · exact Quick74.sound _ _ _ _ cert37
  · exact Quick74.sound _ _ _ _ cert38
  · exact Quick74.sound _ _ _ _ cert39
  · exact Quick74.sound _ _ _ _ cert40
  · exact Quick74.sound _ _ _ _ cert41
  · exact Quick74.sound _ _ _ _ cert42
  · exact Quick74.sound _ _ _ _ cert43
  · exact Quick74.sound _ _ _ _ cert44
  · exact Quick74.sound _ _ _ _ cert45
  · exact Quick74.sound _ _ _ _ cert46
  · exact Quick74.sound _ _ _ _ cert47
  · exact Quick74.sound _ _ _ _ cert48
  · exact Quick74.sound _ _ _ _ cert49
  · exact Quick74.sound _ _ _ _ cert50
  · exact Quick74.sound _ _ _ _ cert51
  · exact Quick74.sound _ _ _ _ cert52
  · exact Quick74.sound _ _ _ _ cert53
  · exact Quick74.sound _ _ _ _ cert54
  · exact Quick74.sound _ _ _ _ cert55
  · exact Quick74.sound _ _ _ _ cert56
  · exact Quick74.sound _ _ _ _ cert57
  · exact Quick74.sound _ _ _ _ cert58
  · exact Quick74.sound _ _ _ _ cert59
  · exact Quick74.sound _ _ _ _ cert60
  · exact Quick74.sound _ _ _ _ cert61
  · exact Quick74.sound _ _ _ _ cert62
  · exact Quick74.sound _ _ _ _ cert63
  · exact Quick74.sound _ _ _ _ cert64
  · exact Quick74.sound _ _ _ _ cert65
  · exact Quick74.sound _ _ _ _ cert66
  · exact Quick74.sound _ _ _ _ cert67
  · exact Quick74.sound _ _ _ _ cert68
  · exact Quick74.sound _ _ _ _ cert69
  · exact Quick74.sound _ _ _ _ cert70
  · exact Quick74.sound _ _ _ _ cert71
  · exact Quick74.sound _ _ _ _ cert72
  · exact Quick74.sound _ _ _ _ cert73
  · exact Quick74.sound _ _ _ _ cert74
  · exact Quick74.sound _ _ _ _ cert75
  · exact Quick74.sound _ _ _ _ cert76
  · exact Quick74.sound _ _ _ _ cert77
  · exact Quick74.sound _ _ _ _ cert78
  · exact Quick74.sound _ _ _ _ cert79
  · exact Quick74.sound _ _ _ _ cert80
  · exact Quick74.sound _ _ _ _ cert81
  · exact Quick74.sound _ _ _ _ cert82
  · exact Quick74.sound _ _ _ _ cert83
  · exact Quick74.sound _ _ _ _ cert84
  · exact Quick74.sound _ _ _ _ cert85
  · exact Quick74.sound _ _ _ _ cert86
end Phase74
#print axioms Phase74.outside19
