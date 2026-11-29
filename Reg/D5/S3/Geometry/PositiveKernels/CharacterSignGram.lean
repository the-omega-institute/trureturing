import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.PositiveKernels.CharacterSignGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Source registrations for the zero locus and the separation criterion. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev TestGroup.{g} := ULift.{g} (ZMod 2 × ZMod 2)

private def phase.{g} (x : TestGroup.{g}) : unitary (Plane 1) :=
  if x.down.1 = 0 then 1 else -1

private def sign.{g} (x : TestGroup.{g}) : ℚ :=
  if x.down.2 = 0 then 1 else -1

private theorem phase_sub.{g} (x y : TestGroup.{g}) : phase (x - y) = phase x / phase y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (if a - c = 0 then 1 else -1 : unitary (Plane 1)) =
    (if a = 0 then 1 else -1) / (if c = 0 then 1 else -1)
  fin_cases a <;> fin_cases c <;> decide +kernel

private theorem sign_sub.{g} (x y : TestGroup.{g}) : sign (x - y) = sign x * sign y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (if b - d = 0 then 1 else -1 : ℚ) =
    (if b = 0 then 1 else -1) * (if d = 0 then 1 else -1)
  fin_cases b <;> fin_cases d <;> decide +kernel

private theorem joint.{g} (x : TestGroup.{g}) (hp : (phase x).val.re = 1)
    (hs : sign x = 1) : x = 0 := by
  rcases x with ⟨a, b⟩
  change (if b = 0 then (1 : ℚ) else -1) = 1 at hs
  have ha : a = 0 := by
    by_contra h
    have hne : ((-1 : unitary (Plane 1)).val.re : ℚ) ≠ 1 := by decide +kernel
    exact hne (by simpa only [phase, ite_eq_right h] using hp)
  have hb : b = 0 := by
    by_contra h
    rw [ite_eq_right h] at hs
    norm_num at hs
  subst a
  subst b
  rfl

namespace ZeroLocus

private abbrev Params.{g} :=
  Σ G : Type g, Σ _ : Sub G, Σ q : ℚ, Σ _ : ℚ, Σ _ : (G → unitary (Plane q)),
    Σ _ : (G → ℚ), G

private abbrev signature.{g} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g} (fun p => p.1) (fun _ => ℚ)

private def actual.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, group, _, w, χ, σ, x⟩ y =>
    letI := group
    kernel χ σ w x y) (fun e => nomatch e)

private def phaseOnly.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, group, _, _, χ, σ, x⟩ y =>
    letI := group
    kernel χ σ 1 x y) (fun e => nomatch e)

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [sub : Sub G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    0 ≤ w → w ≤ 1 → ∀ x y,
      (0 < w → -1 ≤ (χ (x - y)).val.re) → (w < 1 → -1 ≤ σ (x - y)) →
      (R.readout () ⟨G, sub, q, w, χ, σ, x⟩ y = 0 ↔
        (0 < w → (χ (x - y)).val.re = -1) ∧ (w < 1 → σ (x - y) = -1))

private theorem phaseOnly_fails.{g} : ¬ arena.{g}.Law phaseOnly.{g} := by
  intro law
  let axis : TestGroup.{g} := ⟨(1, 0)⟩
  have hz : kernel phase sign 1 axis 0 = 0 := by decide +kernel
  have h := (law (χ := phase) (σ := sign) (w := 0) le_rfl zero_le_one axis 0
    (fun hw => (lt_irrefl _ hw).elim) (fun _ => by decide +kernel)).1 hz
  have hs : sign (axis - 0) = 1 := by decide +kernel
  have ha := h.2 zero_lt_one
  rw [hs] at ha
  norm_num at ha

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  let both : TestGroup.{g} := ⟨(1, 1)⟩
  refine ⟨⟨TestGroup.{g}, inferInstance, 1, 1 / 2, phase, sign, both⟩, 0, both, ?_⟩
  change kernel phase sign (1 / 2) both 0 ≠ kernel phase sign (1 / 2) both both
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @kernel_eq_zero_iff_of_active_bounds.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@kernel_eq_zero_iff_of_active_bounds.{g}, phaseOnly.{g}, phaseOnly_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual phaseOnly
    phaseOnly_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_eq_zero_iff_of_active_bounds.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.ZeroLocus.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Weighted

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [sub : Sub G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    ∀ x y, (let A := w * (1 + (χ (x - y)).val.re)
            let B := (1 - w) * (1 + σ (x - y))
            0 ≤ A * B ∨ A ^ 2 ≠ B ^ 2) →
      (R.readout () ⟨G, sub, q, w, χ, σ, x⟩ y = 0 ↔
        (w ≠ 0 → (χ (x - y)).val.re = -1) ∧ (w ≠ 1 → σ (x - y) = -1))

private theorem phaseOnly_fails.{g} : ¬ arena.{g}.Law phaseOnly.{g} := by
  intro law
  let axis : TestGroup.{g} := ⟨(1, 0)⟩
  have hz : kernel phase sign 1 axis 0 = 0 := by decide +kernel
  have h := (law (χ := phase) (σ := sign) (w := 0) axis 0 (Or.inl (by norm_num))).1 hz
  have hs : sign (axis - 0) = 1 := by decide +kernel
  have ha := h.2 zero_ne_one
  rw [hs] at ha
  norm_num at ha

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  let both : TestGroup.{g} := ⟨(1, 1)⟩
  refine ⟨⟨TestGroup.{g}, inferInstance, 1, 1 / 2, phase, sign, both⟩, 0, both, ?_⟩
  change kernel phase sign (1 / 2) both 0 ≠ kernel phase sign (1 / 2) both both
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @kernel_eq_zero_iff.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@kernel_eq_zero_iff.{g}, phaseOnly.{g}, phaseOnly_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual phaseOnly
    phaseOnly_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_eq_zero_iff.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.ZeroLocus.Weighted.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Weighted

end ZeroLocus

namespace Separation

private abbrev Params.{g} := Σ G : Type g, G → ℚ

private abbrev signature.{g} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g} (fun p => p.1) (fun _ => ℚ)

private def actual.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, σ⟩ x => σ x) (fun e => nomatch e)

private def ignoreSign.{g} : Realization signature.{g} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    0 ≤ w → w ≤ 1 → (0 < w → ∀ g, (χ g).val.im ≠ 0 → 0 ≤ q) →
    (0 < w → ∀ x y, (χ (x - y)).val.re = (χ x / χ y).val.re) →
    (w < 1 → ∀ x y, σ (x - y) = σ x * σ y) →
    (IsGramKernel 4 (kernel χ σ w) ↔ (w < 1 → σ 0 = 1) ∧
      ∀ x, (0 < w → (χ x).val.re = 1) → (w < 1 → R.readout () ⟨G, σ⟩ x = 1) → x = 0)

private theorem ignoreSign_fails.{g} : ¬ arena.{g}.Law ignoreSign.{g} := by
  intro law
  have hw₀ : (0 : ℚ) ≤ 1 / 2 := by norm_num
  have hw₁ : (1 / 2 : ℚ) ≤ 1 := by norm_num
  have hq : (0 : ℚ) < 1 / 2 → ∀ g : TestGroup.{g}, (phase g).val.im ≠ 0 → (0 : ℚ) ≤ 1 :=
    fun _ _ _ => zero_le_one
  have hphase (x y : TestGroup.{g}) :
      (phase (x - y)).val.re = (phase x / phase y).val.re :=
    congrArg (fun u => u.val.re) (phase_sub x y)
  have certificate : IsGramKernel 4 (kernel phase.{g} sign (1 / 2)) :=
    (isGramKernel_iff_of_subtraction hw₀ hw₁ hq (fun _ => hphase) (fun _ => sign_sub)).2
      ⟨fun _ => rfl, fun x hp hs => joint x (hp (by norm_num)) (hs (by norm_num))⟩
  let axis : TestGroup.{g} := ⟨(0, 1)⟩
  have h := (law (χ := phase) (σ := sign) hw₀ hw₁ hq
    (fun _ => hphase) (fun _ => sign_sub)).1 certificate
  exact (by decide +kernel : axis ≠ 0) (h.2 axis (fun _ => rfl) (fun _ => rfl))

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  refine ⟨⟨TestGroup.{g}, sign⟩, 0, ⟨(0, 1)⟩, ?_⟩
  change sign (0 : TestGroup.{g}) ≠ sign (⟨(0, 1)⟩ : TestGroup.{g})
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @isGramKernel_iff_of_subtraction.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@isGramKernel_iff_of_subtraction.{g}, ignoreSign.{g}, ignoreSign_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual ignoreSign
    ignoreSign_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGramKernel_iff_of_subtraction.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.Separation.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Weighted

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    0 ≤ w → w ≤ 1 → (0 < w → ∀ g, (χ g).val.im ≠ 0 → 0 ≤ q) →
    (∀ x y, w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
      w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y)) →
    (IsGramKernel 4 (kernel χ σ w) ↔ (w < 1 → σ 0 = 1) ∧
      ∀ x, (0 < w → (χ x).val.re = 1) → (w < 1 → R.readout () ⟨G, σ⟩ x = 1) → x = 0)

private theorem ignoreSign_fails.{g} : ¬ arena.{g}.Law ignoreSign.{g} := by
  intro law
  have hw₀ : (0 : ℚ) ≤ 1 / 2 := by norm_num
  have hw₁ : (1 / 2 : ℚ) ≤ 1 := by norm_num
  have hq : (0 : ℚ) < 1 / 2 → ∀ g : TestGroup.{g}, (phase g).val.im ≠ 0 → (0 : ℚ) ≤ 1 :=
    fun _ _ _ => zero_le_one
  have hphase (x y : TestGroup.{g}) :
      (phase (x - y)).val.re = (phase x / phase y).val.re :=
    congrArg (fun u => u.val.re) (phase_sub x y)
  have certificate : IsGramKernel 4 (kernel phase.{g} sign (1 / 2)) :=
    (isGramKernel_iff_of_subtraction hw₀ hw₁ hq (fun _ => hphase) (fun _ => sign_sub)).2
      ⟨fun _ => rfl, fun x hp hs => joint x (hp (by norm_num)) (hs (by norm_num))⟩
  let axis : TestGroup.{g} := ⟨(0, 1)⟩
  have h := (law (χ := phase) (σ := sign) hw₀ hw₁ hq
    (fun x y => by rw [hphase, plane_re_div, sign_sub])).1 certificate
  exact (by decide +kernel : axis ≠ 0) (h.2 axis (fun _ => rfl) (fun _ => rfl))

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  refine ⟨⟨TestGroup.{g}, sign⟩, 0, ⟨(0, 1)⟩, ?_⟩
  change sign (0 : TestGroup.{g}) ≠ sign (⟨(0, 1)⟩ : TestGroup.{g})
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @isGramKernel_iff.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@isGramKernel_iff.{g}, ignoreSign.{g}, ignoreSign_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual ignoreSign
    ignoreSign_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGramKernel_iff.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.Separation.Weighted.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Weighted

end Separation
end
namespace Span

private abbrev Params.{g} :=
  Σ G : Type g, Σ q : ℚ, Σ _ : ℚ, Σ _ : (G → unitary (Plane q)), G → ℚ

private abbrev signature.{g} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g} (fun p => p.1) (fun _ => ℚ)

private def actual.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, _, w, χ, σ⟩ x => w * (χ x).val.re + (1-w) * σ x)
    (fun e => nomatch e)

/-- Doubling the departure from a self reading fixes one and changes minus one to minus three. -/
private def stretch.{g} : Realization signature.{g} :=
  realize signature (fun r p x => 2 * actual.readout r p x - 1) (fun e => nomatch e)

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    (∀ x y, w * (χ (x - y)).val.re + (1-w) * σ (x - y) =
      w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
      (1-w) * (σ x * σ y)) →
    (IsGramKernel 4 (kernel χ σ w) ↔
      (w * (χ 0).val.re + (1 - w) * σ 0 = 1) ∧
      (∀ z : featureSpan χ σ, 0 ≤ weightedSquare q w z.val) ∧
      (∀ g, -1 ≤ R.readout () ⟨G, q, w, χ, σ⟩ g) ∧
      (∀ g, weightedSquare q w (featureRow χ σ g - featureRow χ σ 0) = 0 → g = 0))

private theorem stretch_fails.{g} : ¬ arena.{g}.Law stretch.{g} := by
  intro law
  have hphase (x y : TestGroup.{g}) :
      (phase (x - y)).val.re = (phase x / phase y).val.re :=
    congrArg (fun u => u.val.re) (phase_sub x y)
  have cert : IsGramKernel 4 (kernel phase.{g} sign (1/2)) :=
    (isGramKernel_iff_of_subtraction (by norm_num) (by norm_num)
      (fun _ _ _ => zero_le_one) (fun _ => hphase) (fun _ => sign_sub)).2
        ⟨fun _ => rfl, fun x hp hs => joint x (hp (by norm_num)) (hs (by norm_num))⟩
  have h := (law (χ := phase) (σ := sign) (w := 1/2)
    (fun x y => by rw [hphase, plane_re_div, sign_sub])).1 cert
  have bound := h.2.2.1 (⟨(1,1)⟩ : TestGroup.{g})
  exact (by decide +kernel :
    ¬ (-1 : ℚ) ≤ stretch.readout ()
      ⟨TestGroup.{g}, 1, 1/2, phase, sign⟩ (⟨(1,1)⟩ : TestGroup.{g})) bound

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro j
  cases j
  refine ⟨⟨TestGroup.{g}, 1, 1/2, phase, sign⟩, 0, ⟨(1,1)⟩, ?_⟩
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @isGramKernel_iff_span.{g}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isGramKernel_iff_span.{g}, stretch, stretch_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ stretch_fails.{g}
  dependence := dependence

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGramKernel_iff_span.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.Span.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "fn", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Span

end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration

/-! Source-bound observation of rank for the finite character-sign Gram sample. A
sample can repeat one point five times, so counting sample indices is an invalid
replacement for observing the dimension of the column space. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram
open scoped Matrix

set_option autoImplicit false

noncomputable section

-- The carrier and its finite index type have independent universes.
set_option linter.checkUnivs false in
private abbrev Params.{g,i} := Σ G : Type g, Σ ι : Type i, Σ _ : Sub G, Σ _ : Fintype ι,
  Σ q : ℚ, Σ _ : ℚ, Σ _ : (G → unitary (Plane q)), G → ℚ

set_option linter.checkUnivs false in
private abbrev signature.{g,i} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g,i}
    (fun p => p.2.1 → p.1) (fun _ => ℕ)

private def actual.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, group, finite, _, w, χ, σ⟩ v =>
    letI := group
    letI := finite
    (Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)).rank) (fun a => nomatch a)

private def sampleCount.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, ι, _, finite, _, _, _, _⟩ _ =>
    @Fintype.card ι finite) (fun a => nomatch a)

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} {ι : Type i} [sub : Sub G] [f : Fintype ι]
      {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ} (v : ι → G),
    (w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re) →
    (w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) →
    let M := Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun j k => sampleFeatures χ σ v k j
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    R.readout () ⟨G, ι, sub, f, q, w, χ, σ⟩ v ≤ D.rank ∧
      (M.PosSemidef ↔ ∀ y : U, 0 ≤ y.val ⬝ᵥ (D *ᵥ y.val)) ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) → M.PosSemidef)

private theorem sampleCount_fails.{g,i} : ¬ arena.{g,i}.Law sampleCount := by
  intro law
  let χ : ULift.{g} ℤ → unitary (Plane 0) := fun _ => 1
  let σ : ULift.{g} ℤ → ℚ := fun _ => 1
  let v : ULift.{i} (Fin 5) → ULift.{g} ℤ := fun _ => 0
  have h := law (χ := χ) (σ := σ) (w := 4 / 3) v
    (fun _ _ _ => by simp [χ]) (fun _ _ _ => by simp [σ])
  have hcount : Fintype.card (ULift.{i} (Fin 5)) ≤ 4 :=
    h.1.trans (by exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 4))
  have impossible : 5 ≤ 4 := by simpa only [Fintype.card_ulift, Fintype.card_fin] using hcount
  exact (by decide : ¬ 5 ≤ 4) impossible

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  classical
  intro j
  let G := ULift.{g} (ZMod 2)
  let I := ULift.{i} (Fin 2)
  let χ : G → unitary (Plane 0) := fun _ => 1
  let σ : G → ℚ := fun x => if x.down = 0 then 1 else -1
  let repeatPoint : I → G := fun _ => 0
  let distinctPoints : I → G := fun k => if k.down = 0 then 0 else 1
  let gram (v : I → G) : Matrix I I ℝ :=
    Matrix.of fun j k => (kernel χ σ 0 (v j) (v k) : ℝ)
  refine ⟨⟨G, I, inferInstance, inferInstance, 0, 0, χ, σ⟩, repeatPoint, distinctPoints, ?_⟩
  change (gram repeatPoint).rank ≠ (gram distinctPoints).rank
  have hrepeat : gram repeatPoint = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    change ((kernel χ σ 0 0 0 : ℚ) : ℝ) = 1 * 1
    norm_num [kernel, σ]
  have hdistinct : gram distinctPoints = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : G).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, σ, hneg]
  rw [hrepeat, hdistinct, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]
  exact ne_of_lt (lt_of_le_of_lt (Matrix.rank_vecMulVec_le _ _) (by decide))

private def family.{g,i} : Registration arena.{g,i} (type_of% @kernel_gram_of_subtraction.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_gram_of_subtraction.{g,i}, sampleCount, sampleCount_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ sampleCount_fails
  dependence := dependence

def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_gram_of_subtraction.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Weighted

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} {ι : Type i} [sub : Sub G] [f : Fintype ι]
      {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ} (v : ι → G),
    (∀ i j, w * (χ (v i - v j)).val.re + (1 - w) * σ (v i - v j) =
      w * ((χ (v i)).val.re * (χ (v j)).val.re +
        q * (χ (v i)).val.im * (χ (v j)).val.im) + (1 - w) * (σ (v i) * σ (v j))) →
    let M := Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun j k => sampleFeatures χ σ v k j
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    R.readout () ⟨G, ι, sub, f, q, w, χ, σ⟩ v ≤ D.rank ∧
      (M.PosSemidef ↔ ∀ y : U, 0 ≤ y.val ⬝ᵥ (D *ᵥ y.val)) ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) → M.PosSemidef)

private theorem sampleCount_fails.{g,i} : ¬ arena.{g,i}.Law sampleCount := by
  intro law
  let χ : ULift.{g} ℤ → unitary (Plane 0) := fun _ => 1
  let σ : ULift.{g} ℤ → ℚ := fun _ => 1
  let v : ULift.{i} (Fin 5) → ULift.{g} ℤ := fun _ => 0
  have h := law (χ := χ) (σ := σ) (w := 4 / 3) v
    (fun _ _ => by change (4 / 3 : ℚ) * 1 + (1 - 4 / 3) * 1 = 4 / 3 * (1*1 + 0*0*0) + (1 - 4 / 3) * (1*1); norm_num)
  have hcount : Fintype.card (ULift.{i} (Fin 5)) ≤ 4 :=
    h.1.trans (by exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 4))
  have impossible : 5 ≤ 4 := by simpa only [Fintype.card_ulift, Fintype.card_fin] using hcount
  exact (by decide : ¬ 5 ≤ 4) impossible

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  classical
  intro j
  let G := ULift.{g} (ZMod 2)
  let I := ULift.{i} (Fin 2)
  let χ : G → unitary (Plane 0) := fun _ => 1
  let σ : G → ℚ := fun x => if x.down = 0 then 1 else -1
  let repeatPoint : I → G := fun _ => 0
  let distinctPoints : I → G := fun k => if k.down = 0 then 0 else 1
  let gram (v : I → G) : Matrix I I ℝ :=
    Matrix.of fun j k => (kernel χ σ 0 (v j) (v k) : ℝ)
  refine ⟨⟨G, I, inferInstance, inferInstance, 0, 0, χ, σ⟩, repeatPoint, distinctPoints, ?_⟩
  change (gram repeatPoint).rank ≠ (gram distinctPoints).rank
  have hrepeat : gram repeatPoint = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    change ((kernel χ σ 0 0 0 : ℚ) : ℝ) = 1 * 1
    norm_num [kernel, σ]
  have hdistinct : gram distinctPoints = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : G).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, σ, hneg]
  rw [hrepeat, hdistinct, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]
  exact ne_of_lt (lt_of_le_of_lt (Matrix.rank_vecMulVec_le _ _) (by decide))

private def family.{g,i} : Registration arena.{g,i} (type_of% @kernel_gram.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_gram.{g,i}, sampleCount, sampleCount_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ sampleCount_fails
  dependence := dependence

def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_gram.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration.Weighted.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Weighted

end

end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration

/-! Source-bound observation of the dimension of the sampled active feature span. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram
namespace CharacterGramExactRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram

set_option autoImplicit false

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params.{g,i} := Σ G : Type g, Σ _ : Type i, Σ q : ℚ, Σ _ : ℚ,
  Σ _ : (G → unitary (Plane q)), G → ℚ

set_option linter.checkUnivs false in
private abbrev signature.{g,i} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g,i}
    (fun p => p.2.1 → p.1) (fun _ => ℕ)

private def actual.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, q, w, χ, σ⟩ v =>
    Module.finrank ℝ
      (Submodule.span ℝ (activeFeatures (sampleFeatures χ σ v) (featureWeights q w))))
    (fun a => nomatch a)

private def activeIndices {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun k => c k ≠ 0 ∧ f k ≠ 0

private def activeIndexCount.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, q, w, χ, σ⟩ v =>
    (activeIndices (sampleFeatures χ σ v) (featureWeights q w)).card) (fun a => nomatch a)

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} {ι : Type i} [Sub G] [Fintype ι]
      {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ} (v : ι → G),
    (w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re) →
    (w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) →
    let M := Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    let radical := LinearMap.ker ((D.toBilin'.restrict U).flip)
    M.rank = Module.finrank ℝ U - Module.finrank ℝ radical ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) →
        M.rank = R.readout () ⟨G, ι, q, w, χ, σ⟩ v)

private abbrev phase.{g} : ULift.{g} (ZMod 2) → unitary (Plane 3) := fun _ => 1

private def parity.{g} (x : ULift.{g} (ZMod 2)) : ℚ := if x.down = 0 then 1 else -1

private theorem weights_nonneg (k : Fin 4) : 0 ≤ featureWeights 3 0 k := by
  fin_cases k <;> norm_num [featureWeights, Matrix.cons_val]

private theorem parity_sub.{g} (x y : ULift.{g} (ZMod 2)) :
    parity (x - y) = parity x * parity y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  fin_cases x <;> fin_cases y <;> decide +kernel

private abbrev repeatPoint.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) := fun _ => 1

private def distinctPoints.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) :=
  fun k => if k.down = 0 then 0 else 1

private abbrev gram.{g,i} (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
    Matrix (ULift.{i} (Fin 2)) (ULift.{i} (Fin 2)) ℝ :=
  Matrix.of fun j k => (kernel phase parity 0 (v j) (v k) : ℝ)

private theorem repeat_rank.{g,i} : (gram repeatPoint.{g,i}).rank = 1 := by
  let e : ULift.{i} (Fin 1) → ULift.{i} (Fin 2) := fun _ => ⟨0⟩
  have hentry (a b : ULift.{i} (Fin 2)) : gram repeatPoint.{g,i} a b = 1 := by
    change (kernel phase parity 0 (1 : ULift.{g} (ZMod 2)) 1 : ℝ) = 1
    norm_num [kernel, parity]
  have houter : gram repeatPoint.{g,i} = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    rw [hentry, Matrix.vecMulVec_apply, one_mul]
  have hminor : (gram repeatPoint.{g,i}).submatrix e e = 1 := by
    ext a b
    rw [Matrix.submatrix_apply, hentry, Matrix.one_apply]
    simp [Subsingleton.elim a b]
  apply le_antisymm
  · rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  · simpa only [hminor, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin] using
      (gram repeatPoint.{g,i}).rank_submatrix_le e e

private theorem distinct_rank.{g,i} : (gram distinctPoints.{g,i}).rank = 2 := by
  have hmatrix : gram distinctPoints.{g,i} = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : ULift.{g} (ZMod 2)).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, parity, hneg]
  rw [hmatrix, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]

private theorem repeat_active_count.{g,i} :
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint = 2 := by
  classical
  change (activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
    (featureWeights 3 0)).card = 2
  have hsupport : activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
      (featureWeights 3 0) = ({0, 3} : Finset (Fin 4)) := by
    ext k
    simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases k <;> norm_num [featureWeights, Matrix.cons_val]
    all_goals
      intro h
      have hval := congrFun h (⟨0⟩ : ULift.{i} (Fin 2))
      norm_num [sampleFeatures, Matrix.cons_val, repeatPoint, parity] at hval
  rw [hsupport]
  decide

private theorem count_fails.{g,i} : ¬ arena.{g,i}.Law activeIndexCount := by
  intro law
  have bad := (law (χ := phase) (σ := parity) (w := 0) repeatPoint.{g,i}
    (fun hw => (hw rfl).elim) (fun _ i j => parity_sub _ _)).2 (fun k _ => weights_nonneg k)
  change (gram repeatPoint.{g,i}).rank =
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint at bad
  rw [repeat_rank, repeat_active_count] at bad
  exact (by decide : (1 : ℕ) ≠ 2) bad

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  intro _
  refine ⟨⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩,
    repeatPoint, distinctPoints, ?_⟩
  have exactRank (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
      (gram v).rank = actual.{g,i}.readout ()
        ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ v :=
    (rank_eq_finrank_activeFeatures_of_subtraction v (fun hw => (hw rfl).elim)
      (fun _ i j => parity_sub (v i) (v j))).2 (fun k _ => weights_nonneg k)
  rw [← exactRank repeatPoint, ← exactRank distinctPoints, repeat_rank, distinct_rank]
  exact (by decide : (1 : ℕ) ≠ 2)

private def family.{g,i} : Registration arena.{g,i}
    (type_of% @rank_eq_finrank_activeFeatures_of_subtraction.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_finrank_activeFeatures_of_subtraction.{g,i}, activeIndexCount, count_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ count_fails
  dependence := dependence

def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_eq_finrank_activeFeatures_of_subtraction.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramExactRegistration.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Weighted

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} {ι : Type i} [Sub G] [Fintype ι]
      {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ} (v : ι → G),
    (∀ i j, w * (χ (v i - v j)).val.re + (1 - w) * σ (v i - v j) =
      w * ((χ (v i)).val.re * (χ (v j)).val.re +
        q * (χ (v i)).val.im * (χ (v j)).val.im) + (1 - w) * (σ (v i) * σ (v j))) →
    let M := Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    let radical := LinearMap.ker ((D.toBilin'.restrict U).flip)
    M.rank = Module.finrank ℝ U - Module.finrank ℝ radical ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) →
        M.rank = R.readout () ⟨G, ι, q, w, χ, σ⟩ v)

private abbrev phase.{g} : ULift.{g} (ZMod 2) → unitary (Plane 3) := fun _ => 1

private def parity.{g} (x : ULift.{g} (ZMod 2)) : ℚ := if x.down = 0 then 1 else -1

private theorem weights_nonneg (k : Fin 4) : 0 ≤ featureWeights 3 0 k := by
  fin_cases k <;> norm_num [featureWeights, Matrix.cons_val]

private theorem parity_sub.{g} (x y : ULift.{g} (ZMod 2)) :
    parity (x - y) = parity x * parity y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  fin_cases x <;> fin_cases y <;> decide +kernel

private abbrev repeatPoint.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) := fun _ => 1

private def distinctPoints.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) :=
  fun k => if k.down = 0 then 0 else 1

private abbrev gram.{g,i} (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
    Matrix (ULift.{i} (Fin 2)) (ULift.{i} (Fin 2)) ℝ :=
  Matrix.of fun j k => (kernel phase parity 0 (v j) (v k) : ℝ)

private theorem repeat_rank.{g,i} : (gram repeatPoint.{g,i}).rank = 1 := by
  let e : ULift.{i} (Fin 1) → ULift.{i} (Fin 2) := fun _ => ⟨0⟩
  have hentry (a b : ULift.{i} (Fin 2)) : gram repeatPoint.{g,i} a b = 1 := by
    change (kernel phase parity 0 (1 : ULift.{g} (ZMod 2)) 1 : ℝ) = 1
    norm_num [kernel, parity]
  have houter : gram repeatPoint.{g,i} = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    rw [hentry, Matrix.vecMulVec_apply, one_mul]
  have hminor : (gram repeatPoint.{g,i}).submatrix e e = 1 := by
    ext a b
    rw [Matrix.submatrix_apply, hentry, Matrix.one_apply]
    simp [Subsingleton.elim a b]
  apply le_antisymm
  · rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  · simpa only [hminor, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin] using
      (gram repeatPoint.{g,i}).rank_submatrix_le e e

private theorem distinct_rank.{g,i} : (gram distinctPoints.{g,i}).rank = 2 := by
  have hmatrix : gram distinctPoints.{g,i} = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : ULift.{g} (ZMod 2)).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, parity, hneg]
  rw [hmatrix, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]

private theorem repeat_active_count.{g,i} :
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint = 2 := by
  classical
  change (activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
    (featureWeights 3 0)).card = 2
  have hsupport : activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
      (featureWeights 3 0) = ({0, 3} : Finset (Fin 4)) := by
    ext k
    simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases k <;> norm_num [featureWeights, Matrix.cons_val]
    all_goals
      intro h
      have hval := congrFun h (⟨0⟩ : ULift.{i} (Fin 2))
      norm_num [sampleFeatures, Matrix.cons_val, repeatPoint, parity] at hval
  rw [hsupport]
  decide

private theorem count_fails.{g,i} : ¬ arena.{g,i}.Law activeIndexCount := by
  intro law
  have bad := (law (χ := phase) (σ := parity) (w := 0) repeatPoint.{g,i}
    (fun i j => by simpa only [zero_mul, sub_zero, one_mul, zero_add] using parity_sub (repeatPoint i) (repeatPoint j))).2 (fun k _ => weights_nonneg k)
  change (gram repeatPoint.{g,i}).rank =
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint at bad
  rw [repeat_rank, repeat_active_count] at bad
  exact (by decide : (1 : ℕ) ≠ 2) bad

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  intro _
  refine ⟨⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩,
    repeatPoint, distinctPoints, ?_⟩
  have exactRank (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
      (gram v).rank = actual.{g,i}.readout ()
        ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ v :=
    (rank_eq_finrank_activeFeatures_of_subtraction v (fun hw => (hw rfl).elim)
      (fun _ i j => parity_sub (v i) (v j))).2 (fun k _ => weights_nonneg k)
  rw [← exactRank repeatPoint, ← exactRank distinctPoints, repeat_rank, distinct_rank]
  exact (by decide : (1 : ℕ) ≠ 2)

private def family.{g,i} : Registration arena.{g,i}
    (type_of% @rank_eq_finrank_activeFeatures.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_finrank_activeFeatures.{g,i}, activeIndexCount, count_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ count_fails
  dependence := dependence

def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_eq_finrank_activeFeatures.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramExactRegistration.Weighted.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Weighted

end

end CharacterGramExactRegistration
end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram
