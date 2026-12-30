module
public import FinalData8
@[expose] public section


namespace EightB

def Universal8 {α : Type} (F : α → Prop) (L : List α) : Prop := ∀ x ∈ L, F x

theorem emp8 {α} {F : α → Prop} : Universal8 F [] := by
  intro x hx
  exact False.elim (List.not_mem_nil hx)

theorem merge8 {α} {F : α → Prop} {L R} (f : Universal8 F L) (g : Universal8 F R) :
    Universal8 F (L++R) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (f x) (g x)

theorem seg8 {α} {F : α → Prop} {L} (i n : Nat) (h : Universal8 F L) :
    Universal8 F ((L.drop i).take n) := by
  intro x hx
  exact h x (((List.take_sublist n _).trans (List.drop_sublist i _)).subset hx)

theorem oneBank8 {α} {F : α → Prop} {B L} (i : Nat)
    (fin : Universal8 F B) (T : List (List α)) (eq : B = T.flatten)
    (hit : T[i]? = some L) : Universal8 F L := by
  intro x hx
  exact fin x (eq.symm ▸ List.mem_flatten.mpr ⟨L,List.mem_of_getElem? hit,hx⟩)

theorem bank8_0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal0 :=
  oneBank8 0 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_0s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal0s0 :=
  oneBank8 0 (bank8_0 fin) [terminal0s0,terminal0s1,terminal0s2,terminal0s3] rfl rfl

theorem bank8_0s1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal0s1 :=
  oneBank8 1 (bank8_0 fin) [terminal0s0,terminal0s1,terminal0s2,terminal0s3] rfl rfl

theorem bank8_0s2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal0s2 :=
  oneBank8 2 (bank8_0 fin) [terminal0s0,terminal0s1,terminal0s2,terminal0s3] rfl rfl

theorem bank8_0s3 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal0s3 :=
  oneBank8 3 (bank8_0 fin) [terminal0s0,terminal0s1,terminal0s2,terminal0s3] rfl rfl

theorem bank8_1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1 :=
  oneBank8 1 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_1s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s0 :=
  oneBank8 0 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s1 :=
  oneBank8 1 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s2 :=
  oneBank8 2 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s3 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s3 :=
  oneBank8 3 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s4 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s4 :=
  oneBank8 4 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s5 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s5 :=
  oneBank8 5 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s6 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s6 :=
  oneBank8 6 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s7 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s7 :=
  oneBank8 7 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s8 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s8 :=
  oneBank8 8 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s9 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s9 :=
  oneBank8 9 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s10 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s10 :=
  oneBank8 10 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s11 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s11 :=
  oneBank8 11 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s12 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s12 :=
  oneBank8 12 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s13 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s13 :=
  oneBank8 13 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s14 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s14 :=
  oneBank8 14 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s15 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s15 :=
  oneBank8 15 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s16 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s16 :=
  oneBank8 16 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s17 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s17 :=
  oneBank8 17 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s18 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s18 :=
  oneBank8 18 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s19 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s19 :=
  oneBank8 19 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s20 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s20 :=
  oneBank8 20 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s21 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s21 :=
  oneBank8 21 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s22 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s22 :=
  oneBank8 22 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s23 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s23 :=
  oneBank8 23 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s24 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s24 :=
  oneBank8 24 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s25 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s25 :=
  oneBank8 25 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s26 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s26 :=
  oneBank8 26 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s27 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s27 :=
  oneBank8 27 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_1s28 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal1s28 :=
  oneBank8 28 (bank8_1 fin) [terminal1s0,terminal1s1,terminal1s2,terminal1s3,terminal1s4,terminal1s5,terminal1s6,terminal1s7,terminal1s8,terminal1s9,terminal1s10,terminal1s11,terminal1s12,terminal1s13,terminal1s14,terminal1s15,terminal1s16,terminal1s17,terminal1s18,terminal1s19,terminal1s20,terminal1s21,terminal1s22,terminal1s23,terminal1s24,terminal1s25,terminal1s26,terminal1s27,terminal1s28] rfl rfl

theorem bank8_2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal2 :=
  oneBank8 2 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_2s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal2s0 :=
  oneBank8 0 (bank8_2 fin) [terminal2s0] rfl rfl

theorem bank8_3 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal3 :=
  oneBank8 3 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_4 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal4 :=
  oneBank8 4 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_4s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal4s0 :=
  oneBank8 0 (bank8_4 fin) [terminal4s0,terminal4s1,terminal4s2] rfl rfl

theorem bank8_4s1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal4s1 :=
  oneBank8 1 (bank8_4 fin) [terminal4s0,terminal4s1,terminal4s2] rfl rfl

theorem bank8_4s2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal4s2 :=
  oneBank8 2 (bank8_4 fin) [terminal4s0,terminal4s1,terminal4s2] rfl rfl

theorem bank8_5 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal5 :=
  oneBank8 5 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_5s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal5s0 :=
  oneBank8 0 (bank8_5 fin) [terminal5s0] rfl rfl

theorem bank8_6 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal6 :=
  oneBank8 6 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_6s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal6s0 :=
  oneBank8 0 (bank8_6 fin) [terminal6s0] rfl rfl

theorem bank8_7 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal7 :=
  oneBank8 7 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_8 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal8 :=
  oneBank8 8 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_8s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal8s0 :=
  oneBank8 0 (bank8_8 fin) [terminal8s0] rfl rfl

theorem bank8_9 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9 :=
  oneBank8 9 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_9s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s0 :=
  oneBank8 0 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s1 :=
  oneBank8 1 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s2 :=
  oneBank8 2 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s3 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s3 :=
  oneBank8 3 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s4 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s4 :=
  oneBank8 4 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s5 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s5 :=
  oneBank8 5 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s6 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s6 :=
  oneBank8 6 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s7 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s7 :=
  oneBank8 7 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s8 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s8 :=
  oneBank8 8 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s9 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s9 :=
  oneBank8 9 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s10 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s10 :=
  oneBank8 10 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s11 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s11 :=
  oneBank8 11 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_9s12 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal9s12 :=
  oneBank8 12 (bank8_9 fin) [terminal9s0,terminal9s1,terminal9s2,terminal9s3,terminal9s4,terminal9s5,terminal9s6,terminal9s7,terminal9s8,terminal9s9,terminal9s10,terminal9s11,terminal9s12] rfl rfl

theorem bank8_10 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal10 :=
  oneBank8 10 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_10s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal10s0 :=
  oneBank8 0 (bank8_10 fin) [terminal10s0,terminal10s1,terminal10s2] rfl rfl

theorem bank8_10s1 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal10s1 :=
  oneBank8 1 (bank8_10 fin) [terminal10s0,terminal10s1,terminal10s2] rfl rfl

theorem bank8_10s2 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal10s2 :=
  oneBank8 2 (bank8_10 fin) [terminal10s0,terminal10s1,terminal10s2] rfl rfl

theorem bank8_11 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal11 :=
  oneBank8 11 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_12 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal12 :=
  oneBank8 12 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_12s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal12s0 :=
  oneBank8 0 (bank8_12 fin) [terminal12s0] rfl rfl

theorem bank8_13 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal13 :=
  oneBank8 13 fin [terminal0,terminal1,terminal2,terminal3,terminal4,terminal5,terminal6,terminal7,terminal8,terminal9,terminal10,terminal11,terminal12,terminal13] rfl rfl

theorem bank8_13s0 {F : List Nat → Prop} (fin : Universal8 F finals) :
    Universal8 F terminal13s0 :=
  oneBank8 0 (bank8_13 fin) [terminal13s0] rfl rfl

end EightB
