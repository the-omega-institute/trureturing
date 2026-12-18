import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-realized audit of the two-adic iterate theorem. The registration reads the hypothesis
`1 ≤ k` as the Boolean decision of `1 ≤ k` at the iterate count `k`. Reading the `1` as `0`, so
that the hypothesis holds at every `k`, is refuted over `ULift ℚ` at `μ = 2`, `k = 0`: the value
`h^[0] 1 = 1` is not an even integer over an odd one, while `1 * 2 = 2` puts `μ` in the first
branch of the right side. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Q := ULift.{u} ℚ

private instance : CharZero Q.{u} :=
  ⟨fun a b h => by simpa using congrArg ULift.down h⟩

/-- No parameter. State: the iterate count `k`. Observation: the decision of `1 ≤ k`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Bool)

/-- The hypothesis `1 ≤ k`. -/
def actual : Realization family :=
  realize family (fun _ _ k => decide (1 ≤ k)) (fun e => nomatch e)

/-- The hypothesis with `1` read as `0`. -/
private def rejected : Realization family :=
  realize family (fun _ _ k => decide (0 ≤ k)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law r := ∀ {K : Type u} [Field K] [CharZero K] {μ : K} {k : ℕ}, r.readout () () k = true →
    ((k = (minpoly ℚ μ).natDegree →
        (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) →
        (fun s : K => μ * s + 2)^[k] 1 = ((2 - (minpoly ℚ μ).coeff 0 : ℚ) : K)) ∧
      (∀ c : ℚ, k = (minpoly ℚ μ).natDegree + 1 →
        (∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1) →
        (fun s : K => μ * s + 2)^[k] 1 = (((fun s : ℚ => c * s + 2)^[k] 1 : ℚ) : K))) ∧
    ((∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * (fun s : K => μ * s + 2)^[k] 1 = (a : K)) ↔
      (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * μ = (a : K)) ∨
      (k = (minpoly ℚ μ).natDegree ∧
        (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧
        ∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * (minpoly ℚ μ).coeff 0 = (a : ℚ)) ∨
      (k = (minpoly ℚ μ).natDegree + 1 ∧ ∃ c : ℚ,
        (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * c = (a : ℚ)) ∧
        ∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1))

/-- With `0 ≤ k` in place of `1 ≤ k`, at `K = ULift ℚ`, `μ = 2`, `k = 0` the left side asks for
`b * 1 = a` with `a` even and `b` odd, which fails, while `1 * 2 = 2` gives the first branch of
the right side. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hiff := (h (K := Q.{u}) (μ := 2) (k := 0) (by simp only [rejected, realize]; decide)).2
  obtain ⟨a, b, ha, hb, hab⟩ := hiff.mpr (Or.inl ⟨2, 1, even_two, odd_one, by simp⟩)
  simp only [Function.iterate_zero, id, mul_one, Int.cast_inj] at hab
  subst hab
  exact Int.not_even_iff_odd.mpr hb ha

/-- The counts `0` and `1` give `false` and `true`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change decide (1 ≤ 0) ≠ decide (1 ≤ 1)
  decide

def source : Registration arena.{u} (type_of% @iterate_two_adic_iff_shape.{u}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @iterate_two_adic_iff_shape.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_two_adic_iff_shape.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape.iterate_two_adic_iff_shape.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family (fun _ _ k => decide (1 ≤ k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape

end
