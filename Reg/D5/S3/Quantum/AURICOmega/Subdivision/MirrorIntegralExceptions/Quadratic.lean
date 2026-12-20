import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Mechanism
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! Source-realized audits of the failure of the classification at a root of the integral
exceptions module: the value of `M γ ρ N` in the root hypothesis of the general form, and the
value of the quadratic `y ^ 2 - T y + n` at the multiplier in the conclusion of the quadratic
existence form. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- Parameters of the integer quadratic `y ^ 2 - T y + n`; state: the point `y`. -/
abbrev quadFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ, ℤ) (fun _ => ℝ) (fun _ => ℝ)

/-- The value `y ^ 2 - T y + n`. -/
def quadActual : Realization quadFamily :=
  realize quadFamily (fun _ p y => y ^ 2 - (p.1 : ℝ) * y + (p.2 : ℝ)) (fun e => nomatch e)

theorem quadDependence : ObservationalDependence quadFamily quadActual := by
  intro _
  refine ⟨⟨0, 0⟩, 1, 2, ?_⟩
  change (1 : ℝ) ^ 2 - ((0 : ℤ) : ℝ) * 1 + ((0 : ℤ) : ℝ) ≠ 2 ^ 2 - ((0 : ℤ) : ℝ) * 2 + ((0 : ℤ) : ℝ)
  norm_num

/-! ### `not_classified_of_root`: the value of `M` in the root hypothesis -/

namespace NotRoot

/-- Parameters: the rationals `γ ρ` and the degree `N`. State: the point `y`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℚ, Σ _ : ℚ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

/-- The value `M γ ρ N y` over the reals. -/
def actual : Realization family :=
  realize family (fun _ p y => M (p.1 : ℝ) (p.2.1 : ℝ) p.2.2 y) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (γ ρ : ℚ) (N : ℕ) {lam : ℝ}, 0 < lam → R.readout () ⟨γ, ρ, N⟩ lam = 0 →
    (∃ m : ℕ, (mirrorStep lam)^[m] (ρ : ℝ) = 1 ∨ (mirrorStep lam)^[m] (ρ : ℝ) = 2) →
    ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
      (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2))

/-- With the constant value `0`, `γ = ρ = 1`, `N = 0` (so that `ρ = 1` is reached at once) and
`lam = √2`, whose conjugate `-√2` lies below `-1`, contradict the frozen classification for
`√2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 1 0 (lam := √2) (by positivity) (by simp [rejected, realize])
    ⟨0, Or.inl (by norm_num)⟩ (fun s => mirrorStep_hits_iff
      (Or.inr Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.exists_conj_sqrt_two) s)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 0, 1⟩, 0, 1, ?_⟩
  change M ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) 1 0 ≠ M ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) 1 1
  norm_num [M, mu]

def source : Registration arena (type_of% @not_classified_of_root) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @not_classified_of_root,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_classified_of_root) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.not_classified_of_root.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.NotRoot.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NotRoot

/-! ### `quadratic_classification_fails`: the quadratic at the multiplier -/

namespace QuadraticFails

abbrev family : Signature := quadFamily

def actual : Realization family :=
  realize family (fun _ p y => y ^ 2 - (p.1 : ℝ) * y + (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (T n : ℤ), 1 ≤ n → n + 2 ≤ T →
    ((n : ℚ) * (3 * n - 2) / T = 1 ∨
      ∃ k : ℕ, 4 * (-2) ^ k * ((n : ℚ) * (3 * n - 2) / T - 1) = (n : ℚ) * (3 * n - 2) / T + 2) →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ R.readout () ⟨T, n⟩ lam = 0 ∧ IsIntegral ℤ lam ∧
      ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2))

/-- With the constant value `1`, the instance `T = 8`, `n = 2` (for which
`n (3 n - 2) / T = 1`) would give `1 = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, -, -, h1, -⟩ := h 8 2 (by norm_num) (by norm_num) (Or.inl (by norm_num))
  norm_num [rejected, realize] at h1

private theorem dependence : ObservationalDependence family actual := quadDependence

def source : Registration arena (type_of% @quadratic_classification_fails) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @quadratic_classification_fails,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_classification_fails) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.quadratic_classification_fails.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.QuadraticFails.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticFails

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
