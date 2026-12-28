/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify legal and determinate colors at a fixed partial observation of one permutation. -/

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery

open Finset

universe u v

variable {I : Type u} {Y : Type v}

/-- The two label maps and four public addresses. -/
structure Problem (I : Type u) (Y : Type v) where
  F : I → Y
  G : I → Y
  a : I
  b : I
  c : I
  t : I
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  tc : t ≠ c

variable (R : Problem I Y)

private def fiber [Fintype I] [DecidableEq Y] (F : I → Y) (d : Y) : Finset I :=
  univ.filter fun x => F x = d

private def twoFibers [Fintype I] [DecidableEq Y] (F : I → Y) (d e : Y) : Finset I :=
  univ.filter fun x => F x = d ∨ F x = e

/-- At least three points lie outside any two distinct colors of the right label map. -/
def TwoColorCap [Fintype I] [DecidableEq Y] : Prop :=
  ∀ d e, d ≠ e → (twoFibers R.G d e).card + 3 ≤ Fintype.card I

/-- The single- and two-color bounds for the right label map. -/
def RightCaps [Fintype I] [DecidableEq Y] : Prop :=
  (∀ d, (fiber R.G d).card + 5 ≤ Fintype.card I) ∧ TwoColorCap R

/-- At least four rows lie outside the left label fiber at the given color. -/
def LeftCap [Fintype I] [DecidableEq Y] (d : Y) : Prop :=
  (fiber R.F d).card + 4 ≤ Fintype.card I

/-- A legal permutation passes both label comparisons. -/
def Legal (p : Equiv.Perm I) : Prop :=
  R.F (p R.a) ≠ R.G (p R.t) ∧ R.F (p R.b) ≠ R.G (p R.c)

/-- Keep the first image and the observed demonstration color fixed. -/
def Conditioned (p q : Equiv.Perm I) : Prop :=
  q R.a = p R.a ∧ R.G (q R.t) = R.G (p R.t)

/-- In the legal fiber with the second image also fixed, the answer is constant. -/
def Determinate (p : Equiv.Perm I) : Prop :=
  Legal R p ∧ ∀ q, Legal R q → Conditioned R p q → q R.b = p R.b →
    R.G (q R.c) = R.G (p R.c)

/-- The two specified colors cover exactly the rows outside the three reserved images. -/
def ResidualCover (p : Equiv.Perm I) : Prop :=
  ∀ x, (R.G x = R.F (p R.b) ∨ R.G x = R.G (p R.c)) ↔
    x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t

private def reserved [DecidableEq I] (p : Equiv.Perm I) : Finset I :=
  {p R.a, p R.b, p R.t}

variable [Fintype I] [DecidableEq I] [DecidableEq Y]

omit [Fintype I] [DecidableEq Y] in
private theorem setValue_keep (p : Equiv.Perm I) {i j x : I}
    (hji : j ≠ i) (hjx : p j ≠ x) : (p.setValue i x) j = p j := by
  have h : j ≠ p.symm x := fun he => hjx (by simp [he])
  simp [Equiv.setValue, Equiv.swap_apply_of_ne_of_ne hji h]

omit [Fintype I] [DecidableEq Y] in
private theorem replace_answer (p : Equiv.Perm I) {x : I}
    (hx : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t) (hd : R.F (p R.b) ≠ R.G x)
    (hp : Legal R p) :
    ∃ q, Legal R q ∧ Conditioned R p q ∧ q R.b = p R.b ∧ q R.c = x := by
  let q := p.setValue R.c x
  have ha : q R.a = p R.a := setValue_keep p R.ac hx.1.symm
  have hb : q R.b = p R.b := setValue_keep p R.bc hx.2.1.symm
  have ht : q R.t = p R.t := setValue_keep p R.tc hx.2.2.symm
  have hc : q R.c = x := Equiv.setValue_eq _ _ _
  exact ⟨q, ⟨by simpa [ha, ht] using hp.1, by rwa [hb, hc]⟩, ⟨ha, congrArg R.G ht⟩, hb, hc⟩

omit [Fintype I] in
omit [DecidableEq Y] in
private theorem determinate_of_cover (p : Equiv.Perm I) (hp : Legal R p)
    (ht : R.t ≠ R.a ∧ R.t ≠ R.b) (hC : ResidualCover R p) : Determinate R p := by
  refine ⟨hp, fun q hq hqA hqB => ?_⟩
  have hqt : q R.t = p R.t := by
    by_contra hne
    have ha : q R.t ≠ p R.a := fun h => ht.1 (q.injective (h.trans hqA.1.symm))
    have hb : q R.t ≠ p R.b := fun h => ht.2 (q.injective (h.trans hqB.symm))
    have hcolor := (hC (q R.t)).mpr ⟨ha, hb, hne⟩
    have hproper := ((hC (p R.t)).mp (hqA.2 ▸ hcolor)).2.2
    exact hproper rfl
  have hc := (hC (q R.c)).mpr
    ⟨fun e => R.ac (q.injective (hqA.1.trans e.symm)),
      fun e => R.bc (q.injective (hqB.trans e.symm)),
      fun e => R.tc (q.injective (hqt.trans e.symm))⟩
  exact hc.resolve_left (fun h => hq.2 (hqB ▸ h.symm))

/-- Determinacy forces three distinct reserved images and an exact two-color cover.
Conversely this cover and legality make the answer determinate. -/
theorem determinate_iff (hTwo : TwoColorCap R) (p : Equiv.Perm I) :
    Determinate R p ↔ Legal R p ∧ (R.t ≠ R.a ∧ R.t ≠ R.b) ∧ ResidualCover R p := by
  constructor
  · intro hp
    let S := reserved R p
    let C := twoFibers R.G (R.F (p R.b)) (R.G (p R.c))
    have hs : S.card ≤ 3 := card_le_three
    have hsub : Sᶜ ⊆ C := by
      intro x hx
      have hres : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t := by
        simpa [S, reserved] using hx
      change x ∈ univ.filter _
      simp only [mem_filter, mem_univ, true_and]
      by_cases he : R.F (p R.b) = R.G x
      · exact Or.inl he.symm
      · obtain ⟨q, hq, hA, hB, hc⟩ := replace_answer R p hres he hp.1
        exact Or.inr (by rw [← hc]; exact hp.2 q hq hA hB)
    have htotal := card_add_card_compl S
    have hC : C.card + 3 ≤ Fintype.card I := hTwo _ _ hp.1.2
    have hle := card_le_card hsub
    have hS : S.card = 3 := by omega
    have hEq : Sᶜ = C := eq_of_subset_of_card_le hsub (by omega)
    have hkeys := card_triple_eq_three_iff.mp hS
    refine ⟨hp.1, ⟨fun e => hkeys.2.1 (congrArg p e.symm),
      fun e => hkeys.2.2 (congrArg p e.symm)⟩, ?_⟩
    intro x
    have hmem := Finset.ext_iff.mp hEq x
    simpa [S, C, reserved, twoFibers] using hmem.symm
  · rintro ⟨hp, ht, hc⟩
    exact determinate_of_cover R p hp ht hc


omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
private theorem reserved_color (p : Equiv.Perm I) (h : ResidualCover R p) {x : I}
    (hx : x = p R.a ∨ x = p R.b ∨ x = p R.t) :
    R.G x ≠ R.F (p R.b) ∧ R.G x ≠ R.G (p R.c) := by
  have hn : ¬ (x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t) := by
    rcases hx with rfl | rfl | rfl <;> simp
  exact not_or.mp (fun e => hn ((h x).mp e))

omit [Fintype I] [DecidableEq Y] in
private theorem conditioned_t (p q : Equiv.Perm I)
    (ht : R.t ≠ R.a) (hC : ResidualCover R p) (hq : Conditioned R p q) :
    q R.t = p R.b ∨ q R.t = p R.t := by
  have ha : q R.t ≠ p R.a := fun e => ht (q.injective (e.trans hq.1.symm))
  by_contra! hh
  have hc := (hC (q R.t)).mpr ⟨ha, hh.1, hh.2⟩
  rw [hq.2] at hc
  have hn := reserved_color R p hC (Or.inr (Or.inr rfl))
  exact hc.elim hn.1 hn.2

private theorem exists_outside_fiber (F : I → Y) (d : Y) (K : Finset I)
    (h : (fiber F d).card + K.card < Fintype.card I) :
    ∃ x, x ∉ K ∧ F x ≠ d := by
  have hcard : (K ∪ fiber F d).card < (univ : Finset I).card := by
    rw [card_univ]
    exact (card_union_le _ _).trans_lt (by rwa [Nat.add_comm])
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, by simpa [fiber] using hx⟩

private theorem residual_label_avoiding (p : Equiv.Perm I)
    {d e : Y} (he : (fiber R.G e).card + 5 ≤ Fintype.card I)
    (hde : ∀ x ∈ (reserved R p)ᶜ, R.G x = d ∨ R.G x = e) (z : I) :
    ∃ x, x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t ∧ x ≠ z ∧ R.G x = d := by
  let K := insert z (reserved R p)
  have hK : K.card ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three 1)
  obtain ⟨x, hx, hg⟩ := exists_outside_fiber R.G e K (by omega)
  have hm : x ≠ z ∧ x ∈ (reserved R p)ᶜ := by
    simpa [K, mem_compl, not_or] using hx
  have hr : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t := by
    simpa [reserved] using hm.2
  exact ⟨x, hr.1, hr.2.1, hr.2.2, hm.1, (hde x hm.2).resolve_right hg⟩

private theorem residual_two_labels (p : Equiv.Perm I) (hG : ∀ d, (fiber R.G d).card + 5 ≤
    Fintype.card I) (hC : ResidualCover R p) (z : I) :
    (∃ x, x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t ∧ x ≠ z ∧ R.G x = R.F (p R.b)) ∧
    (∃ x, x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t ∧ x ≠ z ∧ R.G x = R.G (p R.c)) := by
  have h (x : I) (hx : x ∈ (reserved R p)ᶜ) :
      R.G x = R.F (p R.b) ∨ R.G x = R.G (p R.c) :=
    (hC x).mpr (by simpa [reserved] using hx)
  exact ⟨residual_label_avoiding R p (hG _) h z,
    residual_label_avoiding R p (hG _) (fun x hx => (h x hx).symm) z⟩

private theorem realize_answer (p : Equiv.Perm I) (hp : Legal R p)
    (ht : R.t ≠ R.a ∧ R.t ≠ R.b) {x : I} (hx : x ≠ p R.a ∧ x ≠ p R.t)
    (hF : LeftCap R (R.G x)) :
    ∃ q, Legal R q ∧ Conditioned R p q ∧ q R.c = x := by
  let K : Finset I := {p R.a, p R.t, x}
  have hK : K.card ≤ 3 := card_le_three
  obtain ⟨y, hy, hg⟩ := exists_outside_fiber R.F (R.G x) K (by unfold LeftCap at hF; omega)
  have hy' : y ≠ p R.a ∧ y ≠ p R.t ∧ y ≠ x := by simpa [K] using hy
  let p' := p.setValue R.c x
  have ha : p' R.a = p R.a := setValue_keep p R.ac hx.1.symm
  have ht' : p' R.t = p R.t := setValue_keep p R.tc hx.2.symm
  have hc : p' R.c = x := Equiv.setValue_eq _ _ _
  let q := p'.setValue R.b y
  have qa : q R.a = p R.a := (setValue_keep p' R.ab (by rw [ha]; exact hy'.1.symm)).trans ha
  have qt : q R.t = p R.t := (setValue_keep p' ht.2 (by rw [ht']; exact hy'.2.1.symm)).trans ht'
  have qc : q R.c = x := (setValue_keep p' R.bc.symm (by rw [hc]; exact hy'.2.2.symm)).trans hc
  have qb : q R.b = y := Equiv.setValue_eq _ _ _
  exact ⟨q, ⟨by simpa [qa, qt] using hp.1, by simpa [qb, qc] using hg⟩,
    ⟨qa, congrArg R.G qt⟩, qc⟩

private theorem residual_first_color (p : Equiv.Perm I) (hTwo : TwoColorCap R)
    (hC : ResidualCover R p) :
    ∃ x ∈ (reserved R p)ᶜ, R.G x = R.F (p R.b) := by
  by_contra! hn
  let S := reserved R p
  let C := twoFibers R.G (R.G (p R.c)) (R.G (p R.b))
  have hb : p R.b ∉ Sᶜ := by simp [S, reserved]
  have hsub : insert (p R.b) Sᶜ ⊆ C := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simp [C, twoFibers]
    · have hR : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t := by
        simpa [S, reserved] using h
      have hcolor := ((hC x).mpr hR).resolve_left (hn x h)
      simp [C, twoFibers, hcolor]
  have hcount := card_le_card hsub
  rw [card_insert_of_notMem hb] at hcount
  have hsize : S.card ≤ 3 := card_le_three
  have htotal := card_add_card_compl S
  have hbcolor := reserved_color R p hC (Or.inr (Or.inl rfl))
  have hcap : C.card + 3 ≤ Fintype.card I := hTwo _ _ hbcolor.2.symm
  omega

/-- The complete legal answer set has three distinct labels at the coarser observation. -/
theorem legal_answers (hTwo : TwoColorCap R) (p : Equiv.Perm I) (hp : Determinate R p)
    (hF : LeftCap R (R.F (p R.b)) ∧ LeftCap R (R.G (p R.b))) :
    (R.F (p R.b) ≠ R.G (p R.c) ∧ R.F (p R.b) ≠ R.G (p R.b) ∧
      R.G (p R.c) ≠ R.G (p R.b)) ∧
    ∀ d, (∃ q, Legal R q ∧ Conditioned R p q ∧ R.G (q R.c) = d) ↔
      d = R.F (p R.b) ∨ d = R.G (p R.c) ∨ d = R.G (p R.b) := by
  obtain ⟨hL, ht, hC⟩ := (determinate_iff R hTwo p).mp hp
  have hB := reserved_color R p hC (Or.inr (Or.inl rfl))
  refine ⟨⟨hL.2, hB.1.symm, hB.2.symm⟩, fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨q, _, hq, rfl⟩
    have hca : q R.c ≠ p R.a := fun e => R.ac (q.injective (hq.1.trans e.symm))
    by_cases hb : q R.c = p R.b
    · exact Or.inr (Or.inr (congrArg R.G hb))
    by_cases hT : q R.c = p R.t
    · have ht' := conditioned_t R p q ht.1 hC hq
      have htb := ht'.resolve_right (fun e => R.tc (q.injective (e.trans hT.symm)))
      exact Or.inr (Or.inr (by rw [hT, ← hq.2, htb]))
    exact ((hC (q R.c)).mpr ⟨hca, hb, hT⟩).imp_right Or.inl
  · rintro (rfl | rfl | rfl)
    · obtain ⟨x, hx, he⟩ := residual_first_color R p hTwo hC
      have hxr : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t := by
        simpa [reserved] using hx
      obtain ⟨q, hq, hObs, hqC⟩ := realize_answer R p hL ht ⟨hxr.1, hxr.2.2⟩ (he.symm ▸ hF.1)
      exact ⟨q, hq, hObs, by rwa [hqC]⟩
    · exact ⟨p, hL, ⟨rfl, rfl⟩, rfl⟩
    · have hba : p R.b ≠ p R.a := fun e => R.ab (p.injective e.symm)
      have hbt : p R.b ≠ p R.t := fun e => ht.2 (p.injective e.symm)
      obtain ⟨q, hq, hObs, hqC⟩ := realize_answer R p hL ht ⟨hba, hbt⟩ hF.2
      exact ⟨q, hq, hObs, congrArg R.G hqC⟩


private theorem conditioned_cover_labels (hCaps : RightCaps R) (p q : Equiv.Perm I)
    (ht : R.t ≠ R.a) (hp : ResidualCover R p) (hq : ResidualCover R q)
    (h : Conditioned R p q) :
    (R.F (p R.b) = R.F (q R.b) ∨ R.F (p R.b) = R.G (q R.c)) ∧
    (R.G (p R.c) = R.F (q R.b) ∨ R.G (p R.c) = R.G (q R.c)) := by
  obtain ⟨hx, hy⟩ := residual_two_labels R p hCaps.1 hp (q R.b)
  have hqt := conditioned_t R p q ht hp h
  have aux (x : I) (ha : x ≠ p R.a) (hb : x ≠ p R.b) (ht' : x ≠ p R.t)
      (hqb : x ≠ q R.b) :
      R.G x = R.F (q R.b) ∨ R.G x = R.G (q R.c) := by
    apply (hq x).mpr
    refine ⟨fun he => ha (he.trans h.1), hqb, ?_⟩
    rcases hqt with he | he
    · exact fun ee => hb (ee.trans he)
    · exact fun ee => ht' (ee.trans he)
  obtain ⟨x, xa, xb, xt, xq, xe⟩ := hx
  obtain ⟨y, ya, yb, yt, yq, ye⟩ := hy
  exact ⟨xe ▸ aux x xa xb xt xq, ye ▸ aux y ya yb yt yq⟩

private theorem determinate_alternate_forces_swap (hCaps : RightCaps R) (p q : Equiv.Perm I)
    (hp : Determinate R p) (hq : Determinate R q) (h : Conditioned R p q)
    (hne : R.G (q R.c) ≠ R.G (p R.c)) :
    R.G (q R.c) = R.F (p R.b) ∧ R.G (p R.b) = R.G (p R.t) ∧
      R.F (p R.t) = R.G (p R.c) ∧ q R.b = p R.t ∧ q R.t = p R.b := by
  obtain ⟨hl, ht, hC⟩ := (determinate_iff R hCaps.2 p).mp hp
  obtain ⟨_, _, hCq⟩ := (determinate_iff R hCaps.2 q).mp hq
  obtain ⟨hF, hG⟩ := conditioned_cover_labels R hCaps p q ht.1 hC hCq h
  have hfe := hG.resolve_right (Ne.symm hne)
  have hgd := hF.resolve_left (fun e => hl.2 (e.trans hfe.symm))
  have hbA : q R.b ≠ p R.a := fun e => R.ab (q.injective (h.1.trans e.symm))
  have hbB : q R.b ≠ p R.b := fun e => hl.2 ((congrArg R.F e).symm.trans hfe.symm)
  have hbT : q R.b = p R.t := by
    by_contra hbT
    have hc := (hC (q R.b)).mpr ⟨hbA, hbB, hbT⟩
    rw [hgd, hfe] at hc
    have hres := reserved_color R q hCq (Or.inr (Or.inl rfl))
    exact hc.elim hres.2 hres.1
  have htB := (conditioned_t R p q ht.1 hC h).resolve_right
    (fun e => ht.2 (q.injective (e.trans hbT.symm)))
  exact ⟨hgd.symm, by rw [← htB]; exact h.2,
    by rw [← hbT, ← hfe], hbT, htB⟩

private theorem swapped_determinate (hCaps : RightCaps R) (p : Equiv.Perm I) (hp : Determinate R p)
    (hb : R.G (p R.b) = R.G (p R.t)) (ht' : R.F (p R.t) = R.G (p R.c)) :
    ∃ q, Determinate R q ∧ Conditioned R p q ∧ R.G (q R.c) = R.F (p R.b) ∧
      q R.b = p R.t ∧ q R.t = p R.b := by
  obtain ⟨hl, ht, hC⟩ := (determinate_iff R hCaps.2 p).mp hp
  obtain ⟨x, xa, xb, xt, _, hx⟩ := (residual_two_labels R p hCaps.1 hC (p R.a)).1
  let p' := (Equiv.swap R.b R.t).trans p
  have pa : p' R.a = p R.a := by
    simp [p', Equiv.swap_apply_of_ne_of_ne R.ab ht.1.symm]
  have pb : p' R.b = p R.t := by simp [p']
  have pt : p' R.t = p R.b := by simp [p']
  let q := p'.setValue R.c x
  have ha : q R.a = p R.a := (setValue_keep p' R.ac (by rw [pa]; exact xa.symm)).trans pa
  have hb' : q R.b = p R.t := (setValue_keep p' R.bc (by rw [pb]; exact xt.symm)).trans pb
  have hqt : q R.t = p R.b := (setValue_keep p' R.tc (by rw [pt]; exact xb.symm)).trans pt
  have hc : q R.c = x := Equiv.setValue_eq _ _ _
  have hLegal : Legal R q :=
    ⟨by simpa [ha, hqt, hb] using hl.1, by simpa [hb', hc, hx, ht'] using hl.2.symm⟩
  have hCover : ResidualCover R q := by
    intro y
    rw [ha, hb', hqt, hc, hx, ht']
    simpa [or_comm, and_left_comm, and_comm] using hC y
  exact ⟨q, determinate_of_cover R q hLegal ht hCover, ⟨ha, hqt ▸ hb⟩,
    by rwa [hc], hb', hqt⟩

/-- The determinate answer set has the original label and, exactly under the
two cross-label identities, the alternative label. The corresponding rows must swap. -/
theorem determinate_answers (hCaps : RightCaps R) (p : Equiv.Perm I) (hp : Determinate R p) :
    (∀ d, (∃ q, Determinate R q ∧ Conditioned R p q ∧ R.G (q R.c) = d) ↔
      d = R.G (p R.c) ∨
        (d = R.F (p R.b) ∧ R.G (p R.b) = R.G (p R.t) ∧ R.F (p R.t) = R.G (p R.c))) ∧
    ∀ q, Determinate R q → Conditioned R p q → R.G (q R.c) ≠ R.G (p R.c) →
      q R.b = p R.t ∧ q R.t = p R.b := by
  refine ⟨fun d => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, hq, hc, rfl⟩
    by_cases h : R.G (q R.c) = R.G (p R.c)
    · exact Or.inl h
    · obtain ⟨hd, hG, hF, _, _⟩ := determinate_alternate_forces_swap R hCaps p q hp hq hc h
      exact Or.inr ⟨hd, hG, hF⟩
  · rintro (rfl | ⟨rfl, hG, hF⟩)
    · exact ⟨p, hp, ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨q, hq, hc, hd, _, _⟩ := swapped_determinate R hCaps p hp hG hF
      exact ⟨q, hq, hc, hd⟩
  · intro q hq hc hne
    exact (determinate_alternate_forces_swap R hCaps p q hp hq hc hne).2.2.2

end D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
