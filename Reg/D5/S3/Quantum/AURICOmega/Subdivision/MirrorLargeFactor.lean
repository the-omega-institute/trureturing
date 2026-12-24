import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audit of the large-factor module. The registration reads the conjugate
`σ lam` in the real part of the hypothesis that `σ lam` is not real when its real part is
positive. It is witnessed by the multiplier `3` with the embedding of `ℚ⟮3⟯` into `ℂ` through
`ℝ`, whose factor `|9 (1 - 9)|² = 5184` is at least the constant, and by the start `7/3`, which
reaches `1` in one step and is not on the trivial list. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (conjFamily conjActual conjRejected conjDependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField
open scoped Real

/-! ### `mirrorStep_hits_iff_of_large_factor`: the conjugate in the real part of `hne` -/

namespace Factor

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ),
    (0 < (R.readout () lam σ).re → (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0) →
    (3011 / 96 + 581 * √249 / 288 : ℝ) ≤
      ‖σ (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2))‖ ^ 2 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- At `lam = 3` the embedding through `ℝ` sends `g² (1 - g²)` to `9 (1 - 9) = -72`, and
`72 ^ 2 = 5184` is at least `3011/96 + 581 √249 / 288`. -/
private theorem factor_three :
    (3011 / 96 + 581 * √249 / 288 : ℝ) ≤
      ‖inclC 3 (AdjoinSimple.gen ℚ (3 : ℝ) ^ 2 * (1 - AdjoinSimple.gen ℚ (3 : ℝ) ^ 2))‖ ^ 2 := by
  have hs : √249 ≤ 16 := by
    rw [show (16 : ℝ) = √(16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have e : inclC 3 (AdjoinSimple.gen ℚ (3 : ℝ) ^ 2 * (1 - AdjoinSimple.gen ℚ (3 : ℝ) ^ 2)) =
      ((-72 : ℝ) : ℂ) := by
    rw [map_mul, map_pow, map_sub, map_one, map_pow, inclC_gen]
    push_cast
    norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- Under `mirrorStep 3` the start `7/3` goes to `3 (7/3 - 2) = 1`. -/
private theorem orbit_three : (mirrorStep 3)^[1] ((7/3 : ℚ) : ℝ) = 1 := by
  simp only [Function.iterate_one]
  norm_num [mirrorStep]

/-- `7/3` is not on the trivial list: `4 (-2) ^ k (4/3) = 13/3` has no solution. -/
private theorem rhs_seven_thirds :
    ¬ ((7/3 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((7/3 : ℚ) - 1) = 7/3 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((16 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 13 := by push_cast; linarith
    have h2 : 16 * (-2 : ℤ) ^ k = 13 := by exact_mod_cast h1
    omega

/-- `hne` cannot be dropped. With the constant value `I`, of real part `0`, the hypothesis `hne`
holds for every embedding; the real embedding of `ℚ⟮3⟯` has factor `5184`, and `7/3` reaches `1`
in one step while it is not on the trivial list. -/
theorem rejected_law : ¬ arena.Law conjRejected := by
  intro h
  exact rhs_seven_thirds ((h (lam := 3) (inclC 3) (by simp [conjRejected, realize])
    factor_three (7/3)).1 ⟨1, Or.inl orbit_three⟩)

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_large_factor) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using
      @mirrorStep_hits_iff_of_large_factor,
    conjRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    conjRejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_large_factor) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor.mirrorStep_hits_iff_of_large_factor.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor.Factor.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "domain", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Factor

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor

end
