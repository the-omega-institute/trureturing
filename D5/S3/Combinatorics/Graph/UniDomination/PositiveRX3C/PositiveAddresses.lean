/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveAddresses
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Addresses for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveNormalized

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open PositiveExactOne (Formula)

/-- The least matching address strictly below the limit. -/
def least (test : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 => (least test n).or (if test n then some n else none)

theorem least_none (test : Nat → Bool) (n : Nat) :
    least test n = none ↔ ∀ i < n, test i = false := by
  induction n with
  | zero => simp [least]
  | succ n ih =>
    simp only [least]
    cases h : least test n with
    | none =>
      have h' := ih.mp h
      cases ht : test n
      · simp only [ht,Bool.false_eq_true,ite_false,Option.none_or,true_iff]
        exact fun i hi => if he : i = n then he ▸ ht else h' i (by omega)
      · simp only [ht,ite_true,Option.none_or,reduceCtorEq,false_iff]
        exact fun he => by have := he n (by omega); simp_all
    | some s =>
      simp only [Option.some_or,reduceCtorEq,false_iff]
      intro he
      have e := ih.mpr (fun i hi => he i (by omega))
      rw [e] at h
      contradiction

theorem least_some (test : Nat → Bool) (n k : Nat) :
    least test n = some k ↔ k < n ∧ test k = true ∧ ∀ i < k, test i = false := by
  induction n generalizing k with
  | zero => simp [least]
  | succ n ih =>
    cases h : least test n with
    | none =>
      have h' := (least_none test n).mp h
      simp only [least,h,Option.none_or]
      cases ht : test n
      · simp only [ht,Bool.false_eq_true,ite_false,reduceCtorEq,false_iff]
        rintro ⟨hl,hk,_⟩
        have : k = n ∨ k < n := by omega
        rcases this with rfl | hk'
        · simp_all
        · have := h' k hk'
          simp_all
      · simp only [ht,ite_true,Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨by omega,ht,h'⟩
        · rintro ⟨hl,hk,_⟩
          by_contra hn
          have := h' k (by omega)
          simp_all
    | some s =>
      obtain ⟨hs,ht,hmin⟩ := (ih s).mp h
      simp only [least,h,Option.some_or,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega,ht,hmin⟩
      · rintro ⟨_,hk,hl⟩
        rcases lt_trichotomy s k with hsk | rfl | hks
        · have := hl s hsk
          simp_all
        · rfl
        · have := hmin k hks
          simp_all

def matchLabel (g : Formula) (bound s t : Nat) : Bool :=
  labelAt g bound t == labelAt g bound s

def matchLater (g : Formula) (bound s t : Nat) : Bool :=
  matchLabel g bound s t && decide (s < t)

def slotCount (g : Formula) := 15*(g.length+1)

def successor (g : Formula) (bound s : Nat) : Nat :=
  ((least (matchLater g bound s) (slotCount g)).or
    (least (matchLabel g bound s) (slotCount g))).getD 0

theorem matchLabel_eq (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (s t : Fin (((g.length+1)*5)*3)) :
    matchLabel g bound s.val t.val = true ↔
      Positive.slotLabel (Positive.normalize (indexed g bound)) t =
      Positive.slotLabel (Positive.normalize (indexed g bound)) s := by
  simp only [matchLabel,beq_iff_eq,← label_read g bound hb s, ← label_read g bound hb t]
  exact ⟨fun h => (Positive.normalizedLabelNumber _ _).injective (Fin.ext h),fun h => by rw [h]⟩

theorem successor_eq (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (s : Fin (((g.length+1)*5)*3)) :
    successor g bound s.val =
      (Positive.scanNext (Positive.slotLabel (Positive.normalize (indexed g bound))) s).val := by
  let label := Positive.slotLabel (Positive.normalize (indexed g bound))
  let t := Positive.nextOccurrence label s
  have ht : label t = label s := Positive.nextOccurrence_label label s
  have hl : (((g.length+1)*5)*3) = slotCount g := by unfold slotCount; omega
  have htf : t.val < slotCount g := by rw [← hl]; exact t.isLt
  have htm : matchLabel g bound s.val t.val = true := (matchLabel_eq g bound hb s t).mpr ht
  have hcond (i : Nat) (hi : i < slotCount g) :
      matchLabel g bound s.val i = true ↔ label ⟨i, by omega⟩ = label s :=
    matchLabel_eq g bound hb s ⟨i,by omega⟩
  rw [Positive.scanNext_eq]
  rcases Positive.nextOccurrence_order label s with ⟨hlt,hmin⟩ | ⟨_,hall⟩
  · change s.val < t.val at hlt
    have he : least (matchLater g bound s.val) (slotCount g) = some t.val := by
      apply (least_some _ _ _).mpr
      refine ⟨htf,by simp [matchLater,htm,hlt],fun i hi => ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hh
      have hi' : i < slotCount g := by omega
      have hh' : matchLabel g bound s.val i = true ∧ decide (s.val < i) = true := by
        simpa only [matchLater,Bool.and_eq_true] using hh
      obtain ⟨hm,ho⟩ := hh'
      have ht' := hmin ⟨i,by omega⟩ ((hcond i hi').mp hm) (of_decide_eq_true ho)
      change t.val ≤ i at ht'
      omega
    simp [successor,he,t,label]
  · have noLater : least (matchLater g bound s.val) (slotCount g) = none := by
      apply (least_none _ _).mpr
      intro i hi
      apply Bool.eq_false_iff.mpr
      intro hh
      have hh' : matchLabel g bound s.val i = true ∧ decide (s.val < i) = true := by
        simpa only [matchLater,Bool.and_eq_true] using hh
      obtain ⟨hm,ho⟩ := hh'
      have ht' := (hall ⟨i,by omega⟩ ((hcond i hi).mp hm)).1
      change i ≤ s.val at ht'
      have ho' : s.val < i := of_decide_eq_true ho
      omega
    have he : least (matchLabel g bound s.val) (slotCount g) = some t.val := by
      apply (least_some _ _ _).mpr
      refine ⟨htf,htm,fun i hi => ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hm
      have hi' : i < slotCount g := by omega
      have ht' := (hall ⟨i,by omega⟩ ((hcond i hi').mp hm)).2
      change t.val ≤ i at ht'
      omega
    simp [successor,noLater,he,t,label]

def localOffset (tag : Fin 42) (k : Fin 3) : Nat :=
  match Positive.columnTagNumber.symm tag with
  | .inl slot => 3*k.val+slot.val
  | .inr c => (Positive.rowTagNumber (Positive.staticTable c k)).val

def rowAddress (g : Formula) (bound column : Nat) (k : Fin 3) : Nat :=
  let tag : Fin 42 := ⟨column%42,by omega⟩
  let block := column/42
  if tag.val < 3 ∧ k = 0 then
    let dest := successor g bound (3*block+tag.val)
    42*(dest/3)+dest%3
  else 42*block+localOffset tag k

theorem address_static (g : Formula) (bound : Nat)
    (b : Fin ((g.length+1)*5)) (tag : Positive.StaticTag) (k : Fin 3) :
    rowAddress g bound (Positive.columnNumber _ (.inr (b,tag))).val k =
      (Positive.rowNumber _ (b,Positive.staticTable tag k)).val := by
  let t := Positive.columnTagNumber (.inr tag)
  have ht : 3 ≤ t.val := by
    change 3 ≤ 3 + _
    omega
  have hd : (42*b.val+t.val)/42 = b.val := by have := t.isLt; omega
  have hm : (42*b.val+t.val)%42 = t.val := by have := t.isLt; omega
  rw [Positive.columnNumber_static_val,Positive.rowNumber_val]
  change rowAddress g bound (42*b.val+t.val) k = _
  simp only [rowAddress,hd,hm,show ¬(t.val < 3 ∧ k = 0) by omega,ite_false]
  have e : (⟨t.val, by have := t.isLt; omega⟩ : Fin 42) = t := Fin.ext rfl
  rw [e]
  simp [localOffset,t]

theorem address_right (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (b : Fin ((g.length+1)*5)) (s k : Fin 3) :
    rowAddress g bound (Positive.columnNumber _ (.inl (b,s))).val k =
      (Positive.rowNumber _ (Positive.rowAt
        (Positive.wire (Positive.normalize (indexed g bound))) (.inl (b,s)) k)).val := by
  have hd : (42*b.val+s.val)/42 = b.val := by have := s.isLt; omega
  have hm : (42*b.val+s.val)%42 = s.val := by have := s.isLt; omega
  rw [Positive.columnNumber_right_val]
  simp only [rowAddress,hd,hm]
  by_cases hk : k = 0
  · subst k
    simp only [s.isLt,true_and,ite_true]
    let t := Positive.wire (Positive.normalize (indexed g bound)) (b,s)
    change 42*(successor g bound (3*b.val+s.val)/3)+
      successor g bound (3*b.val+s.val)%3 =
      (Positive.rowNumber _ (t.1,Positive.port 0 t.2)).val
    have es := successor_eq g bound hb (Positive.slotNumber (b,s))
    rw [Positive.slotNumber_val] at es
    have et := Positive.wire_apply_scan (Positive.normalize (indexed g bound)) (b,s)
    have en := congrArg (fun s => (Positive.slotNumber s).val) et
    rw [Equiv.apply_symm_apply] at en
    change (Positive.slotNumber t).val = _ at en
    rw [Positive.slotNumber_val] at en
    change 3*t.1.val+t.2.val = _ at en
    rw [es,← en,Positive.rowNumber_val,Positive.rowTagNumber_port]
    simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
    have := t.2.isLt
    omega
  · have e : (⟨s.val, by have := s.isLt; omega⟩ : Fin 42) =
        Positive.columnTagNumber (.inl s) := Fin.ext rfl
    rw [ite_eq_right (show ¬(s.val < 3 ∧ k = 0) from fun h => hk h.2),e]
    simp [localOffset, Positive.rowAt, Positive.rightPerm, hk, Positive.rowNumber_val,
      Positive.rowTagNumber_port]

theorem rowAddress_eq (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (c : Fin (3 * Positive.parameter g.length)) (k : Fin 3) :
    rowAddress g bound c.val k =
      (Positive.columnRows (Positive.wire (Positive.normalize (indexed g bound))) c k).val := by
  obtain ⟨z,rfl⟩ := (Positive.columnNumber ((g.length+1)*5)).surjective c
  rw [Positive.columnRows_apply,Equiv.symm_apply_apply]
  cases z with
  | inl q =>
    obtain ⟨b,s⟩ := q
    exact address_right g bound hb b s k
  | inr q =>
    obtain ⟨b,t⟩ := q
    exact address_static g bound b t k

def cell (g : Formula) (bound row column : Nat) : Bool :=
  (row == rowAddress g bound column 0) || (row == rowAddress g bound column 1) ||
    (row == rowAddress g bound column 2)

theorem cell_eq (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (i c : Fin (3 * Positive.parameter g.length)) :
    cell g bound i.val c.val = (Positive.toRX3C (indexed g bound)).bits i c := by
  simp only [cell,rowAddress_eq g bound hb]
  exact Positive.readCell_eq_bits _ _ _

end Foucaud45946.PositiveMachine
