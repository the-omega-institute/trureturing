import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audits of the orbit statements of the large conjugate module: the image
`σ t` of the start in the hypothesis that it is not real, and the conjugate `σ lam` in the
hypothesis that it is not real. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField
open scoped Real

/-! ### `iterate_ne_of_im_le`: the image of the start -/

namespace Im

/-- Parameters: the multiplier and the embedding. State: the start. Observation: its image. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ lam : ℝ, ℚ⟮lam⟯ →+* ℂ)
    (fun p => ℚ⟮p.1⟯) (fun _ => ℂ)

/-- The image of the start under the embedding. -/
def actual : Realization family :=
  realize family (fun _ p t => p.2 t) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => Complex.I) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ),
    3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → 3/2 ≤ |(σ (AdjoinSimple.gen ℚ lam)).re| →
    ∀ {t : ℚ⟮lam⟯}, (R.readout () ⟨lam, σ⟩ t).im ≠ 0 →
    3 * |(σ (AdjoinSimple.gen ℚ lam)).im| ≤ |(σ t).im| → ∀ (n : ℕ),
    (mirrorStep lam)^[n] (t : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (t : ℝ) ≠ 2

/-- With the constant value `I`, the inclusion of `ℚ⟮3⟯` and the start `1` pass every
hypothesis, and the start reads `1` at `n = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hg : inclC 3 (AdjoinSimple.gen ℚ (3 : ℝ)) = ((3 : ℝ) : ℂ) := inclC_gen 3
  have := h (lam := 3) (inclC 3)
    (by rw [hg, Complex.norm_real, Real.norm_eq_abs]; norm_num)
    (by rw [hg, Complex.ofReal_re]; norm_num)
    (t := 1) (by simp [rejected, realize])
    (by rw [hg, map_one, Complex.ofReal_im, Complex.one_im]; norm_num) 0
  exact this.1 rfl

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, inclC 0⟩, 0, 1, ?_⟩
  change inclC 0 0 ≠ inclC 0 1
  rw [map_zero, map_one]
  exact zero_ne_one

def source : Registration arena (type_of% @iterate_ne_of_im_le) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_ne_of_im_le,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_ne_of_im_le) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.iterate_ne_of_im_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Im.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Im

/-! ### `iterate_lam_mul_ne`: the conjugate -/

namespace Ray

/-- Parameter: the multiplier. State: the embedding. Observation: the conjugate `σ lam`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℂ) (fun _ => ℂ)

/-- The image of the multiplier under the embedding. -/
def actual : Realization family :=
  realize family (fun _ lam σ => σ (AdjoinSimple.gen ℚ lam)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => Complex.I) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), (R.readout () lam σ).im ≠ 0 →
    3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ →
    ∀ x : ℚ, 0 < x → ∀ n : ℕ,
      (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 1 ∧ (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 2

/-- With the constant value `I`, the real conjugate `2 + √2` of `2 - √2` passes every
hypothesis, and `(2/13) (2 - √2)` reaches `2` in four steps. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h (lam := 2 - √2) conjS (by simp [rejected, realize]) three_le_norm_conjS
    two_mul_le_norm_conjS (2/13) (by norm_num) 4).2 orbit_mul

/-- The inclusion and the conjugate embedding of `ℚ⟮2 - √2⟯` send `2 - √2` to different
values. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨2 - √2, inclC (2 - √2), conjS, ?_⟩
  change inclC (2 - √2) (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) ≠
    conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))
  rw [inclC_gen, conjS_gen]
  intro he
  have := Complex.ofReal_injective he
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  linarith

def source : Registration arena (type_of% @iterate_lam_mul_ne) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_lam_mul_ne,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_lam_mul_ne) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.iterate_lam_mul_ne.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Ray.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ray

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
