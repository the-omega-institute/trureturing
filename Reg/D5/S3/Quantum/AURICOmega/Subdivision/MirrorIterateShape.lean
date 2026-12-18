import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FieldLift

/-! Source-realized audit of the two-adic iterate theorem. The registration reads the iterate
count `k` of the value `h^[k] 1` on the left side of the two-adic equivalence in the second
conjunct, with `h s = μ * s + 2`, as the map `n ↦ h^[n] 1` of the field `K` and the multiplier
`μ`. Reading that count as `0` is refuted over `ULift ℚ` at `μ = 2`, `k = 1`: the left side then
asks for `b * 1 = a` with `a` even and `b` odd, which fails, while `1 * 2 = 2` puts `μ` in the
first branch of the right side. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Q := ULift.{u} ℚ

/-- Parameters: a field `K` with its field structure and the multiplier `μ`. State: the iterate
count. Observation: the value `h^[n] 1` with `h s = μ * s + 2`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((K : Type u) × (_ : Field K) × K) (fun _ => ℕ)
    (fun p => p.1)

/-- The value `h^[n] 1` at the count `n`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p n => letI := p.2.1; (fun s : p.1 => p.2.2 * s + 2)^[n] 1)
    (fun e => nomatch e)

/-- The count read as `0`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.1; (fun s : p.1 => p.2.2 * s + 2)^[0] 1)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {K : Type u} [field : Field K] [CharZero K] {μ : K} {k : ℕ}, 1 ≤ k →
    (∀ q : ℚ,
        ((fun s : K => μ * s + 2)^[k] 1 = (q : K) →
          1 ≤ (minpoly ℚ μ).natDegree ∧ (minpoly ℚ μ).natDegree ≤ k) ∧
        (k = (minpoly ℚ μ).natDegree →
          ((fun s : K => μ * s + 2)^[k] 1 = (q : K) ↔
            (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧
              (minpoly ℚ μ).coeff 0 = 2 - q)) ∧
        (k = (minpoly ℚ μ).natDegree + 1 →
          ((fun s : K => μ * s + 2)^[k] 1 = (q : K) ↔
            ∃ c : ℚ, (∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1) ∧
              q = (fun s : ℚ => c * s + 2)^[k] 1))) ∧
    ((∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * r.readout () ⟨K, field, μ⟩ k = (a : K)) ↔
      (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * μ = (a : K)) ∨
      (k = (minpoly ℚ μ).natDegree ∧
        (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧
        ∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * (minpoly ℚ μ).coeff 0 = (a : ℚ)) ∨
      (k = (minpoly ℚ μ).natDegree + 1 ∧ ∃ c : ℚ,
        (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * c = (a : ℚ)) ∧
        ∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1))

/-- With the count read as `0`, at `K = ULift ℚ`, `μ = 2`, `k = 1` the left side asks for
`b * 1 = a` with `a` even and `b` odd, which fails, while `1 * 2 = 2` gives the first branch of
the right side. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hiff := (h (K := Q.{u}) (μ := 2) (k := 1) le_rfl).2
  obtain ⟨a, b, ha, hb, hab⟩ := hiff.mpr (Or.inl ⟨2, 1, even_two, odd_one, by simp⟩)
  simp only [rejected, realize, Function.iterate_zero, id, mul_one, Int.cast_inj] at hab
  subst hab
  exact Int.not_even_iff_odd.mpr hb ha

/-- At `K = ULift ℚ` and `μ = 2` the counts `0` and `1` give the values `1` and `4`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 2⟩, 0, 1, ?_⟩
  change (fun s : Q.{u} => 2 * s + 2)^[0] 1 ≠ (fun s : Q.{u} => 2 * s + 2)^[1] 1
  intro h
  have h2 := congrArg ULift.down h
  norm_num at h2

def source : Registration arena.{u} (type_of% @iterate_two_adic_iff_shape.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @iterate_two_adic_iff_shape.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_two_adic_iff_shape.{u}) (Realization family.{u}) Unit Unit where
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
  readout := some (realize family.{u}
    (fun _ p n => letI := p.2.1; (fun s : p.1 => p.2.2 * s + 2)^[n] 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape

end
