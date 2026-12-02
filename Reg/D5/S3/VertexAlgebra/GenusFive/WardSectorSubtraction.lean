import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift

/-! The low-sector sum and the frame constant are polynomial observations. -/

namespace Reg.D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction

open LeanInformationAudit MvPolynomial
open scoped Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.GenusFive
  (lowExponentSum lowExponentSum_eq sub_lowExponentSum_factorization coeff_substituted_remainder)

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

private abbrev Parameters.{u, v} :=
  Σ σ : Type u, Σ R : Type v, Σ _ : CommRing R, Σ _ : Fintype σ, σ →₀ ℕ

private abbrev sectorPolynomial.{u, v} (p : Parameters.{u, v}) : Type (max u v) :=
  letI := p.2.2.1
  MvPolynomial p.1 p.2.1

private abbrev signature.{u, v} :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u, v} sectorPolynomial sectorPolynomial

private def sectorReadout.{u, v} (_ : Unit) (p : Parameters.{u, v}) (f : sectorPolynomial p) :
    sectorPolynomial p :=
  @lowExponentSum _ _ p.2.2.1 p.2.2.2.1 f p.2.2.2.2

private def lowSectors.{u, v} : Realization signature.{u, v} :=
  realize _ sectorReadout (fun e => nomatch e)

private def wrongSectors.{u, v} : Realization signature.{u, v} :=
  realize _ (fun _ p _ => letI := p.2.2.1; 1) (fun e => nomatch e)

private def unionLaw.{u, v} (readout : Realization signature.{u, v}) : Prop :=
  ∀ {σ : Type u} {R : Type v} [CommRing R] [Fintype σ]
    (f : MvPolynomial σ R) (k : σ →₀ ℕ),
    readout.readout () ⟨σ, R, inferInstance, inferInstance, k⟩ f =
      ∑ d ∈ @Finset.filter _ (fun d => ∃ i, d i < k i) (Classical.decPred _) f.support,
        monomial d (f.coeff d)

private def factorLaw.{u, v} (readout : Realization signature.{u, v}) : Prop :=
  ∀ {σ : Type u} {R : Type v} [CommRing R] [Fintype σ]
    (f : MvPolynomial σ R) (k : σ →₀ ℕ),
    ∃ g : MvPolynomial σ R,
      f - readout.readout () ⟨σ, R, inferInstance, inferInstance, k⟩ f =
        monomial k 1 * g ∧ g.coeff 0 = f.coeff k

private abbrev unionArena.{u, v} : Arena := ⟨signature, unionLaw.{u, v}⟩
private abbrev factorArena.{u, v} : Arena := ⟨signature, factorLaw.{u, v}⟩

private theorem unionRejected.{u, v} : ¬ unionArena.{u, v}.Law wrongSectors := by
  intro h
  have bad := h (σ := ULift.{u} Unit) (R := ULift.{v} ℤ) 0 0
  simp [wrongSectors, realize] at bad

private theorem factorRejected.{u, v} : ¬ factorArena.{u, v}.Law wrongSectors := by
  intro h
  obtain ⟨g, hfactor, hg⟩ := h (σ := ULift.{u} Unit) (R := ULift.{v} ℤ) 0 0
  have he : -(1 : MvPolynomial (ULift.{u} Unit) (ULift.{v} ℤ)) = g := by
    simpa [wrongSectors, realize, ← MvPolynomial.C_apply] using hfactor
  rw [← he] at hg
  simp at hg

private theorem lowDependence.{u, v} : ObservationalDependence signature.{u, v} lowSectors := by
  intro _
  classical
  let k := Finsupp.single (ULift.up () : ULift.{u} Unit) 1
  refine ⟨⟨ULift.{u} Unit, ULift.{v} ℤ, inferInstance, inferInstance, k⟩, 0, 1, ?_⟩
  change lowExponentSum 0 k ≠ lowExponentSum 1 k
  have hk : ∃ i, (0 : ULift.{u} Unit →₀ ℕ) i < k i :=
    ⟨ULift.up (), by simp [k]⟩
  rw [lowExponentSum_eq, lowExponentSum_eq]
  simp only [support_zero, Finset.filter_empty, Finset.sum_empty, support_one,
    Finset.filter_singleton, hk, ite_true, Finset.sum_singleton, coeff_one,
    monomial_zero', C_1]
  exact zero_ne_one

private def unionFamily.{u, v} :
    Registration unionArena.{u, v} (type_of% @lowExponentSum_eq.{u, v}) where
  actual := lowSectors
  bridge := Iff.rfl
  variation := ⟨@lowExponentSum_eq, wrongSectors, unionRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ unionRejected
  dependence := lowDependence

private def factorFamily.{u, v} :
    Registration factorArena.{u, v} (type_of% @sub_lowExponentSum_factorization.{u, v}) where
  actual := lowSectors
  bridge := Iff.rfl
  variation := ⟨@sub_lowExponentSum_factorization, wrongSectors, factorRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ factorRejected
  dependence := lowDependence

def unionAudit.{u, v} :
    Contract.Registration.{_, 0, 1, 0, 0, 0, max (u + 1) (v + 1), max u v, 0, max u v, 0, 0}
    (@lowExponentSum_eq.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction.unionUnit
  realizationName := ``unionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unionArena.{u, v}⟩
  objectArena := .source ⟨unionArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unionArena.{u, v} ⟨unionFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ sectorReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def factorAudit.{u, v} :
    Contract.Registration.{_, 0, 1, 0, 0, 0, max (u + 1) (v + 1), max u v, 0, max u v, 0, 0}
    (@sub_lowExponentSum_factorization.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction.factorUnit
  realizationName := ``factorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨factorArena.{u, v}⟩
  objectArena := .source ⟨factorArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source factorArena.{u, v} ⟨factorFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ sectorReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev CoefficientParameters.{v} := Σ R : Type v, CommRing R

private abbrev coefficientSignature.{v} :=
  Reg.Support.UniverseSingleReadout.signature CoefficientParameters.{v}
    (fun p => letI := p.2; Polynomial p.1) (fun p => p.1)

private def coefficientReadout.{v} (_ : Unit) (p : CoefficientParameters.{v})
    (frame : (coefficientSignature.{v}).State p) : p.1 :=
  letI := p.2
  frame.coeff 0

private def frameConstant.{v} : Realization coefficientSignature.{v} :=
  realize _ coefficientReadout (fun e => nomatch e)

private def wrongCoefficient.{v} : Realization coefficientSignature.{v} :=
  realize _ (fun _ p _ => letI := p.2; 0) (fun e => nomatch e)

private def coefficientLaw.{u, v} (readout : Realization coefficientSignature.{v}) : Prop :=
  ∀ {σ : Type u} {R : Type v} [CommRing R] [Fintype σ]
    (f : MvPolynomial σ R) (k : σ →₀ ℕ)
    (q : σ → R[X]) (_hq : ∀ i, (q i).coeff 0 = 0) (u : R[X]),
    let N := ∑ i, k i
    let p := u * (f - lowExponentSum f k).eval₂ Polynomial.C q
    p.coeff N = readout.readout () ⟨R, inferInstance⟩ u *
      (∏ i, (q i).coeff 1 ^ k i) * f.coeff k ∧
      ∀ n < N, p.coeff n = 0

private abbrev coefficientArena.{u, v} : Arena := ⟨coefficientSignature, coefficientLaw.{u, v}⟩

private theorem coefficientRejected.{u, v} : ¬ coefficientArena.{u, v}.Law wrongCoefficient := by
  intro h
  have hz : lowExponentSum (1 : MvPolynomial (ULift.{u} Unit) (ULift.{v} ℤ)) 0 = 0 := by
    rw [lowExponentSum_eq]
    simp
  have bad := (h (σ := ULift.{u} Unit) (R := ULift.{v} ℤ) 1 0 (fun _ => 0)
    (fun _ => Polynomial.coeff_zero _) 1).1
  simp [wrongCoefficient, realize, hz] at bad

private theorem coefficientDependence.{v} :
    ObservationalDependence coefficientSignature.{v} frameConstant := by
  intro _
  refine ⟨⟨ULift.{v} ℤ, inferInstance⟩, 0, 1, ?_⟩
  simp [frameConstant, realize, coefficientReadout]

private def coefficientFamily.{u, v} :
    Registration coefficientArena.{u, v} (type_of% @coeff_substituted_remainder.{u, v}) where
  actual := frameConstant
  bridge := Iff.rfl
  variation := ⟨@coeff_substituted_remainder, wrongCoefficient, coefficientRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ coefficientRejected
  dependence := coefficientDependence

def coefficientAudit.{u, v} :
    Contract.Registration.{_, 0, 1, 0, 0, 0, v + 1, v, 0, v, 0, 0}
    (@coeff_substituted_remainder.{u, v}) (Realization coefficientSignature.{v}) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction.coefficientUnit
  realizationName := ``coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientArena.{u, v}⟩
  objectArena := .source ⟨coefficientArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientArena.{u, v} ⟨coefficientFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ coefficientReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.VertexAlgebra.GenusFive.WardSectorSubtraction
