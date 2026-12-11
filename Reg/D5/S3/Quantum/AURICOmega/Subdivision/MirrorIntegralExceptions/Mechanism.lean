import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Source-realized audits of the mechanism of the integral exceptions module: the value of `mu`
over the reals at rational parameters, the value of `M`, the point reached by the start `2 + x`
and by the start at a root, the value of `M` in the root hypothesis of the integrality
statement, and the value `mu γ ρ N` in the inequality of the existence of a root, over the reals
and over the rationals. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

/-- `1 / 2` is not an algebraic integer. -/
theorem not_isIntegral_half : ¬ IsIntegral ℤ (1 / 2 : ℝ) := by
  intro h
  have h' : IsIntegral ℤ (algebraMap ℚ ℝ (1 / 2)) := by simpa using h
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at h'
  obtain ⟨y, hy⟩ := h'
  have h2 : (2 * y : ℚ) = 1 := by rw [algebraMap_int_eq, eq_intCast] at hy; rw [hy]; norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega

/-! ### `mu_ratCast`: `mu` over the reals at rational parameters -/

namespace RatCast

/-- Parameters: the rationals `γ ρ`. State: the index `j`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℚ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `mu γ ρ j` computed over the reals. -/
def actual : Realization family :=
  realize family (fun _ p j => mu (p.1 : ℝ) (p.2 : ℝ) j) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (γ ρ : ℚ) (j : ℕ), ((mu γ ρ j : ℚ) : ℝ) = R.readout () ⟨γ, ρ⟩ j

/-- With the constant value `0`, `γ = ρ = 1` and `j = 0` would give `1 = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h 1 1 0
  norm_num [rejected, realize, mu] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change mu ((1 : ℚ) : ℝ) ((0 : ℚ) : ℝ) 0 ≠ mu ((1 : ℚ) : ℝ) ((0 : ℚ) : ℝ) 1
  norm_num [mu]

def source : Registration arena (type_of% @mu_ratCast) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mu_ratCast,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mu_ratCast) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.mu_ratCast.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.RatCast.source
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
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RatCast

/-! ### `M_identity`: the value of `M` -/

namespace Identity

/-- Parameters: `γ ρ` and the degree `N`. State: the point `y`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

/-- The value `M γ ρ N y`. -/
def actual : Realization family :=
  realize family (fun _ p y => M p.1 p.2.1 p.2.2 y) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (γ ρ : ℝ) (N : ℕ) (y : ℝ),
    (3 * γ * y + 1) * R.readout () ⟨γ, ρ, N⟩ y
      = γ * (ρ + 2 * ∑ i ∈ range N, y ^ (i + 1) + 3 * y ^ (N + 1)) - (mu γ ρ N - 1) * y ^ N

/-- With the constant value `0`, `γ = ρ = y = 0` and `N = 0` would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h 0 0 0 0
  norm_num [rejected, realize, mu] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 0, 1⟩, 0, 1, ?_⟩
  change M (0 : ℝ) 0 1 0 ≠ M (0 : ℝ) 0 1 1
  norm_num [M, mu]

def source : Registration arena (type_of% @M_identity) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @M_identity,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@M_identity) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.M_identity.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Identity.source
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
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Identity

/-! ### `address_of_key`: the point reached by `2 + x` -/

namespace Key

/-- Parameters: the multiplier `lam` and the offset `x`. State: the length `j` of the last block
of corner steps, less one. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `2 + x` after `j + 3` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p j => (mirrorStep p.1)^[j + 3] (2 + p.2)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam x e : ℝ} (j : ℕ), 0 < lam → 0 ≤ e →
    x * (e + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) = 2 * lam ^ j →
    R.readout () ⟨lam, x⟩ j = e

/-- With the constant point `0`, `lam = 1`, `x = 1/2`, `e = 1` and `j = 0` satisfy the
relation and would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (lam := 1) (x := 1 / 2) (e := 1) 0 one_pos zero_le_one (by norm_num)
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 1⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0 + 3] (2 + 1 : ℝ) ≠ (mirrorStep 0)^[1 + 3] (2 + 1 : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @address_of_key) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @address_of_key,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@address_of_key) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.address_of_key.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Key.source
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
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Key

/-! ### `address_of_root`: the point reached by the start at a root -/

namespace Root

/-- Parameters: `γ ρ` and the root `lam`. State: the degree `N`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `2 + 2 γ / (mu γ ρ N - 1)` after `N + 3` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p N => (mirrorStep p.2.2)^[N + 3]
    (2 + 2 * p.1 / (mu p.1 p.2.1 N - 1))) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {γ ρ lam : ℝ} {N : ℕ}, 0 ≤ ρ → 0 < lam → M γ ρ N lam = 0 →
    R.readout () ⟨γ, ρ, lam⟩ N = ρ

/-- With the constant point `0`, `γ = -1`, `ρ = 1`, `N = 1` and the root `lam = 1` of
`M (-1) 1 1 = y - 1` would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (γ := -1) (ρ := 1) (lam := 1) (N := 1) zero_le_one one_pos (by norm_num [M, mu])
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 0, 1⟩, 0, 1, ?_⟩
  change (mirrorStep 1)^[0 + 3] (2 + 2 * 0 / (mu 0 0 0 - 1) : ℝ) ≠
    (mirrorStep 1)^[1 + 3] (2 + 2 * 0 / (mu 0 0 1 - 1) : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @address_of_root) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @address_of_root,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@address_of_root) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.address_of_root.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Root.source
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
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Root

/-! ### `isIntegral_of_M_root`: the value of `M` in the root hypothesis -/

namespace Integral

/-- Parameters: `γ ρ` and the point `lam`. State: the degree `N`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `M γ ρ N lam`. -/
def actual : Realization family :=
  realize family (fun _ p N => M p.1 p.2.1 N p.2.2) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {γ ρ lam : ℝ} {N : ℕ}, (∀ j < N, ∃ z : ℤ, mu γ ρ j = z) →
    R.readout () ⟨γ, ρ, lam⟩ N = 0 → IsIntegral ℤ lam

/-- With the constant value `0` and `N = 0`, the point `1/2` would be an algebraic integer. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_isIntegral_half (h (γ := 0) (ρ := 0) (lam := 1 / 2) (N := 0)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (by simp [rejected, realize]))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 0, 2⟩, 0, 1, ?_⟩
  change M (0 : ℝ) 0 0 2 ≠ M (0 : ℝ) 0 1 2
  norm_num [M, mu]

def source : Registration arena (type_of% @isIntegral_of_M_root) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @isIntegral_of_M_root,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isIntegral_of_M_root) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.isIntegral_of_M_root.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Integral.source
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

end Integral

/-! ### `M_root_exists`: the value `mu γ ρ N` in the inequality -/

namespace RootExists

/-- Parameters: `γ ρ`. State: the degree `N`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `mu γ ρ N`. -/
def actual : Realization family :=
  realize family (fun _ p N => mu p.1 p.2 N) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1000) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {γ ρ : ℝ} {N : ℕ}, 0 < γ → 0 < ρ → 1 ≤ N →
    γ * (ρ + 2 * N + 3) < R.readout () ⟨γ, ρ⟩ N - 1 →
    (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ M γ ρ N lam = 0) ∧
      0 < 2 * γ / (mu γ ρ N - 1) ∧ 2 * γ / (mu γ ρ N - 1) < 1

/-- With the constant value `1000`, `γ = ρ = 1` and `N = 1` would give a positive root of
`M 1 1 1 = y + 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, hl0, -, hM⟩ := (h (γ := 1) (ρ := 1) (N := 1) one_pos one_pos le_rfl
    (by norm_num [rejected, realize])).1
  norm_num [M, mu] at hM
  linarith

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change mu (1 : ℝ) 0 0 ≠ mu (1 : ℝ) 0 1
  norm_num [mu]

def source : Registration arena (type_of% @M_root_exists) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @M_root_exists,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@M_root_exists) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.M_root_exists.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.RootExists.source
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
      path := #["body", "body", "body", "body", "body", "body", "domain", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RootExists

/-! ### `classification_fails_of_family`: the value `mu γ ρ N` over the rationals -/

namespace Family

/-- Parameters: the rationals `γ ρ`. State: the degree `N`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℚ, ℚ) (fun _ => ℕ) (fun _ => ℚ)

/-- The value `mu γ ρ N`. -/
def actual : Realization family :=
  realize family (fun _ p N => mu p.1 p.2 N) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1000) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (γ ρ : ℚ) (N : ℕ), 0 < γ → 0 < ρ → 1 ≤ N →
    γ * (ρ + 2 * N + 3) < R.readout () ⟨γ, ρ⟩ N - 1 →
    (∀ j < N, ∃ z : ℤ, mu γ ρ j = z) →
    (ρ = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (ρ - 1) = ρ + 2) →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ M (γ : ℝ) (ρ : ℝ) N lam = 0 ∧
      ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2))

/-- With the constant value `1000`, `γ = ρ = 1` and `N = 1` would give a positive root of
`M 1 1 1 = y + 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hint : ∀ j < 1, ∃ z : ℤ, mu (1 : ℚ) 1 j = z := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨1, by norm_num [mu]⟩
  obtain ⟨lam, hl0, -, -, hM, -⟩ := h 1 1 1 one_pos one_pos le_rfl
    (by norm_num [rejected, realize]) hint (Or.inl rfl)
  norm_num [M, mu] at hM
  linarith

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change mu (1 : ℚ) 0 0 ≠ mu (1 : ℚ) 0 1
  norm_num [mu]

def source : Registration arena (type_of% @classification_fails_of_family) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @classification_fails_of_family,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@classification_fails_of_family) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.classification_fails_of_family.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Family.source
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
      path := #["body", "body", "body", "body", "body", "body", "domain", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Family

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
