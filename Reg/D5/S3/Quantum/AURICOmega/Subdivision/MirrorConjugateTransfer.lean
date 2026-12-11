import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! Source-realized audits of the conjugate transfer module. Each registration reads one quantity
of the conclusion: the point reached by the image of a field element under the conjugate
reading, the point reached by a rational start under the conjugate reading, and the point
reached by a rational start under the reading in the clause `= 1` of the transferred
classification. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField

/-- The inclusion of `ℚ⟮lam⟯` in `ℝ`. -/
private def inclR (lam : ℝ) : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom

private theorem inclR_gen (lam : ℝ) : inclR lam (AdjoinSimple.gen ℚ lam) = lam :=
  AdjoinSimple.coe_gen ℚ lam

private theorem inclR_one : inclR 1 1 = 1 := map_one _

/-! ### `iterate_map_of_hits`: the point reached by `σ t` -/

namespace Element

/-- Parameters: the multiplier `lam`, an embedding `σ` of `ℚ⟮lam⟯` into `ℝ` and the number of
steps `n`. State: the start `t` in `ℚ⟮lam⟯`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ lam : ℝ, Σ _ : ℚ⟮lam⟯ →+* ℝ, ℕ)
    (fun p => ℚ⟮p.1⟯) (fun _ => ℝ)

/-- The point reached from `σ t` after `n` steps of `mirrorStep (σ lam)`. -/
def actual : Realization family :=
  realize family (fun _ p t => (mirrorStep (p.2.1 (AdjoinSimple.gen ℚ p.1)))^[p.2.2] (p.2.1 t))
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ), 0 < σ (AdjoinSimple.gen ℚ lam) →
    ∀ (n : ℕ) (t : ℚ⟮lam⟯),
    ((mirrorStep lam)^[n] (t : ℝ) = 1 ∨ (mirrorStep lam)^[n] (t : ℝ) = 2) →
    0 < σ t ∧ R.readout () ⟨lam, σ, n⟩ t = (mirrorStep lam)^[n] (t : ℝ)

/-- With the constant point `0`, the start `t = 1` of `ℚ⟮1⟯` with `n = 0` and the inclusion
would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < inclR 1 (AdjoinSimple.gen ℚ (1 : ℝ)) := by rw [inclR_gen]; exact one_pos
  have := (h 1 (inclR 1) hpos 0 1 (Or.inl (by simp))).2
  simp [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, inclR 1, 0⟩, 1, 2, ?_⟩
  change inclR 1 1 ≠ inclR 1 2
  rw [map_one, map_ofNat]
  norm_num

def source : Registration arena (type_of% @iterate_map_of_hits) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_map_of_hits,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_map_of_hits) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.iterate_map_of_hits.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.Element.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Element

/-! ### `iterate_map_of_hits_rat`: the point reached by a rational start -/

namespace RatStart

/-- Parameters: the multiplier `lam`, an embedding `σ` of `ℚ⟮lam⟯` into `ℝ` and the number of
steps `n`. State: the rational start `q`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ lam : ℝ, Σ _ : ℚ⟮lam⟯ →+* ℝ, ℕ)
    (fun _ => ℚ) (fun _ => ℝ)

/-- The point reached from `q` after `n` steps of `mirrorStep (σ lam)`. -/
def actual : Realization family :=
  realize family (fun _ p q => (mirrorStep (p.2.1 (AdjoinSimple.gen ℚ p.1)))^[p.2.2] (q : ℝ))
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ), 0 < σ (AdjoinSimple.gen ℚ lam) →
    ∀ (n : ℕ) (q : ℚ),
    ((mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) →
    R.readout () ⟨lam, σ, n⟩ q = (mirrorStep lam)^[n] (q : ℝ)

/-- With the constant point `0`, the start `q = 1` with `n = 0` would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < inclR 1 (AdjoinSimple.gen ℚ (1 : ℝ)) := by rw [inclR_gen]; exact one_pos
  have := h 1 (inclR 1) hpos 0 1 (Or.inl (by simp))
  simp [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, inclR 1, 0⟩, 1, 2, ?_⟩
  change ((1 : ℚ) : ℝ) ≠ ((2 : ℚ) : ℝ)
  norm_num

def source : Registration arena (type_of% @iterate_map_of_hits_rat) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_map_of_hits_rat,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_map_of_hits_rat) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.iterate_map_of_hits_rat.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.RatStart.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RatStart

/-! ### `mirrorStep_hits_iff_of_pos_conj`: the point reached in the clause `= 1` -/

namespace Transfer

/-- Parameters: the multiplier `lam` and the rational start `q`. State: the number of steps `n`.
-/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `q` after `n` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p n => (mirrorStep p.1)^[n] (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ), 0 < σ (AdjoinSimple.gen ℚ lam) →
    (∀ q : ℚ, ((∃ n : ℕ, (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 1 ∨
        (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2))) →
    ∀ q : ℚ, ((∃ n : ℕ, R.readout () ⟨lam, q⟩ n = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2))

/-- With the constant point `1`, the classification at `lam = √2` (inclusion of `ℚ⟮√2⟯`, whose
conjugate `-√2` lies below `-1`) would put `3` on the list, but `3 ≠ 1` and `8 (-2) ^ k = 5` has
no solution. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) := by
    rw [inclR_gen]; positivity
  have H := mirrorStep_hits_iff (lam := √2)
    (Or.inr Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.exists_conj_sqrt_two)
  rw [← inclR_gen √2] at H
  have := (h √2 (inclR √2) hpos H 3).1 ⟨0, Or.inl (by simp [rejected, realize])⟩
  rcases this with h3 | ⟨k, hk⟩
  · norm_num at h3
  · have hk' : (-2 : ℚ) ^ k = 5 / 8 := by linarith
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow] at hk'
      rcases Nat.eq_zero_or_pos k with h0 | hk0
      · subst h0; norm_num at hk'
      · have : (2 : ℚ) ≤ 2 ^ k := by
          calc (2 : ℚ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk0
        linarith
    · rw [ho.neg_pow] at hk'
      have : (0 : ℚ) < 2 ^ k := by positivity
      linarith

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 3⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0] ((3 : ℚ) : ℝ) ≠ (mirrorStep 0)^[1] ((3 : ℚ) : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_pos_conj) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_of_pos_conj,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_pos_conj) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.mirrorStep_hits_iff_of_pos_conj.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer.Transfer.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transfer

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
