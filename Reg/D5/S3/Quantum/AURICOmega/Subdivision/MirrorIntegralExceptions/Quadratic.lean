import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Mechanism
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! Source-realized audits of the quadratic multipliers of the integral exceptions module: the
point reached by the closed-form start, and the value of the quadratic `y ^ 2 - T y + n` at the
multiplier, in the root hypothesis of the integer forms and in the conclusion of the existence
form. -/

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

/-! ### `quadratic_address`: the point reached by the closed-form start -/

namespace Quadratic

/-- Parameters: the real coefficients `T n`. State: the multiplier `lam`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

/-- The point reached from `2 + 2 T / (3 T ^ 2 + 2 T - 3 n + 2)` after five steps of
`mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p lam => (mirrorStep lam)^[5]
    (2 + 2 * p.1 / (3 * p.1 ^ 2 + 2 * p.1 - 3 * p.2 + 2))) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {T n lam : ℝ}, 0 < T → 0 ≤ n * (3 * n - 2) → 0 < lam →
    lam ^ 2 - T * lam + n = 0 → R.readout () ⟨T, n⟩ lam = n * (3 * n - 2) / T

/-- With the constant point `0`, the double root `lam = 1` of `y ^ 2 - 2 y + 1` would give
`0 = 1/2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (T := 2) (n := 1) (lam := 1) two_pos (by norm_num) one_pos (by norm_num)
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 7, ?_⟩
  change (mirrorStep 0)^[5] (2 + 2 * 1 / (3 * 1 ^ 2 + 2 * 1 - 3 * 0 + 2) : ℝ) ≠
    (mirrorStep 7)^[5] (2 + 2 * 1 / (3 * 1 ^ 2 + 2 * 1 - 3 * 0 + 2) : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @quadratic_address) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @quadratic_address,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_address) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.quadratic_address.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Quadratic.source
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
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quadratic

/-! ### `quadratic_address_int`: the quadratic in the root hypothesis -/

namespace QuadraticInt

abbrev family : Signature := quadFamily

def actual : Realization family :=
  realize family (fun _ p y => y ^ 2 - (p.1 : ℝ) * y + (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {T n : ℤ}, 1 ≤ n → ∀ {lam : ℝ}, 0 < lam → R.readout () ⟨T, n⟩ lam = 0 →
    let x0 : ℚ := 2 + 2 * T / (3 * T ^ 2 + 2 * T - 3 * n + 2)
    (2 < x0 ∧ x0 < 3) ∧ (mirrorStep lam)^[5] (x0 : ℝ) = (n : ℝ) * (3 * n - 2) / T

/-- With the constant value `0`, `T = 0`, `n = 1` and `lam = 1` would give `2 < 2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (T := 0) (n := 1) le_rfl (lam := 1) one_pos (by simp [rejected, realize])).1.1
  norm_num at this

private theorem dependence : ObservationalDependence family actual := quadDependence

def source : Registration arena (type_of% @quadratic_address_int) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @quadratic_address_int,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_address_int) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.quadratic_address_int.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.QuadraticInt.source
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
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticInt

/-! ### `quadratic_not_classified`: the quadratic in the root hypothesis -/

namespace NotClassified

abbrev family : Signature := quadFamily

def actual : Realization family :=
  realize family (fun _ p y => y ^ 2 - (p.1 : ℝ) * y + (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {T n : ℤ}, 1 ≤ n → ∀ {lam : ℝ}, 0 < lam → R.readout () ⟨T, n⟩ lam = 0 →
    (∃ m : ℕ, (mirrorStep lam)^[m] ((n : ℝ) * (3 * n - 2) / T) = 1 ∨
      (mirrorStep lam)^[m] ((n : ℝ) * (3 * n - 2) / T) = 2) →
    ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
      (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2))

/-- With the constant value `0`, `T = n = 1` (so that `n (3 n - 2) / T = 1`) and `lam = √2`,
whose conjugate `-√2` lies below `-1`, contradict the frozen classification for `√2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (T := 1) (n := 1) le_rfl (lam := √2) (by positivity) (by simp [rejected, realize])
    ⟨0, Or.inl (by norm_num)⟩ (fun s => mirrorStep_hits_iff
      (Or.inr Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.exists_conj_sqrt_two) s)

private theorem dependence : ObservationalDependence family actual := quadDependence

def source : Registration arena (type_of% @quadratic_not_classified) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @quadratic_not_classified,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_not_classified) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.quadratic_not_classified.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.NotClassified.source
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
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NotClassified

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
