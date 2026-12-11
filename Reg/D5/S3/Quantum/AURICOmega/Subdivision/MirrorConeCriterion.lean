import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audits of the cone criterion module. The cone criterion registration reads the
slope `κ` in the hypothesis `0 < κ`; the right half-plane registration reads the conjugate
`σ lam` in the hypothesis that it is not real. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (conjS conjS_gen sqrt_two_bounds orbit_start rhs_start conjFamily conjActual conjRejected
    conjDependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField
open scoped Real

/-! ### `mirrorStep_hits_iff_of_cone`: the slope -/

namespace Cone

/-- The golden multiplier `(1 + √5) / 2` sends `4` to `1 + √5` and then to `2`. -/
private theorem golden_orbit :
    (mirrorStep ((1 + √5) / 2))^[2] ((4 : ℚ) : ℝ) = 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have c1 : (2 : ℝ) < ((4 : ℚ) : ℝ) := by norm_num
  have c2 : (2 : ℝ) < 1 + √5 := by linarith
  have e1 : mirrorStep ((1 + √5) / 2) ((4 : ℚ) : ℝ) = 1 + √5 := by
    simp only [mirrorStep, c1, ↓reduceIte]; push_cast; ring
  have e2 : mirrorStep ((1 + √5) / 2) (1 + √5) = 2 := by
    simp only [mirrorStep, c2, ↓reduceIte]; nlinarith
  rw [Function.iterate_succ_apply, e1, Function.iterate_one, e2]

/-- `4` is not on the trivial list. -/
private theorem rhs_four :
    ¬ ((4 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((4 : ℚ) - 1) = 4 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((2 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h2 : 2 * (-2 : ℤ) ^ k = 1 := by exact_mod_cast h1
    omega

/-- No parameter. State: the slope `κ`. Observation: the slope. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization family :=
  realize family (fun _ _ κ => κ) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {κ : ℝ}, 0 < R.readout () () κ → ∀ {S : Set ℂ},
    (∀ s : ℂ, ‖s - 1‖ ≤ 1 → |s.im| < κ * s.re →
      (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ S) →
    (∀ s ∈ S, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ S) →
    (∀ s ∈ S, 0 ≤ s.re) →
    (∀ s ∈ S, |s.im| < κ * (1 + s.re)) →
    (∀ x : ℚ, 0 < x → σ (AdjoinSimple.gen ℚ lam) * (x : ℂ) ∉ S) →
    κ * (σ (AdjoinSimple.gen ℚ lam)).re ≤ |(σ (AdjoinSimple.gen ℚ lam)).im| → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant slope reading `1`, the slope `κ = 0` and the empty set `S` pass every
hypothesis for the multiplier `(1 + √5) / 2`, and `4` reaches `2` while it is not on the trivial
list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (lam := (1 + √5) / 2) (inclC _) (κ := 0) (by simp [rejected, realize])
    (S := ∅) (fun s _ hs => absurd hs (by simp)) (fun s hs => absurd hs (by simp))
    (fun s hs => absurd hs (by simp)) (fun s hs => absurd hs (by simp))
    (fun x _ => by simp) (by simp) 4).1 ⟨2, Or.inr golden_orbit⟩
  exact rhs_four this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_cone) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_of_cone,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_cone) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion.mirrorStep_hits_iff_of_cone.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion.Cone.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cone

/-! ### `mirrorStep_hits_iff_of_right`: the conjugate -/

namespace Right

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), 0 < (σ (AdjoinSimple.gen ℚ lam)).re →
    (R.readout () lam σ).im ≠ 0 →
    3 / 2 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 - (σ (AdjoinSimple.gen ℚ lam)).re → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant value `I`, the real conjugate `2 + √2` of `2 - √2` has positive real part
and `|y|² - Re y = 4 + 3√2 ≥ 3/2`, and `28/13` reaches `2` while it is not on the trivial
list. -/
theorem rejected_law : ¬ arena.Law conjRejected := by
  intro h
  have hs := sqrt_two_bounds
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hre : 0 < (conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))).re := by
    rw [conjS_gen, Complex.ofReal_re]; linarith
  have hm : 3 / 2 ≤ ‖conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))‖ ^ 2 -
      (conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))).re := by
    rw [conjS_gen, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  exact rhs_start ((h (lam := 2 - √2) conjS hre (by simp [conjRejected, realize]) hm
    (28/13)).1 ⟨5, Or.inr orbit_start⟩)

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_right) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using @mirrorStep_hits_iff_of_right,
    conjRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    conjRejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_right) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion.mirrorStep_hits_iff_of_right.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion.Right.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjFamily conjActual.readout conjActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Right

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
