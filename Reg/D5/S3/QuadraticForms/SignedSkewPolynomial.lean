import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.QuadraticForms.SignedSkewPolynomial
import Mathlib.Topology.Constructions
import Mathlib.Algebra.Group.ULift

/-! Register the determinant evaluation in the singularity implication. -/

set_option autoImplicit false
noncomputable section

open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.SignedSkewPolynomial (exists_continuous_odd_of_skewFamily)

namespace Reg.D5.S3.QuadraticForms.SignedSkewPolynomial

universe u

private abbrev SkewFamily (m : ℕ) (X : Type u) := X → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ
private abbrev Params := Σ m : ℕ, Σ X : Type u, SkewFamily m X

abbrev determinantSignature : Signature where
  Params := Params.{u}
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def determinantActual : Realization determinantSignature.{u} :=
  realize determinantSignature (fun _ p x => (p.2.2 x).det) (fun e => nomatch e)

def determinantRejected : Realization determinantSignature.{u} :=
  realize determinantSignature (fun _ p x => (p.2.2 x).det + 1) (fun e => nomatch e)

abbrev determinantArena : Arena where
  signature := determinantSignature.{u}
  Law model := ∀ {m : ℕ} (_hm : Odd m) {X : Type u} [TopologicalSpace X] [Neg X]
    (A : SkewFamily m X)
    (_hcont : ∀ i j, Continuous (fun x => A x i j))
    (_hneg : ∀ x, A (-x) = -A x)
    (_hskew : ∀ x, (A x)ᵀ = -A x),
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f (-x) = -f x) ∧
      ∀ x, f x = 0 → model.readout () ⟨m, X, A⟩ x = 0

private def specimen (x : ULift.{u} ℝ) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ :=
  !![0, x.down; -x.down, 0]

private theorem specimen_continuous (i j : Fin (2 * 1)) :
    Continuous (fun x : ULift.{u} ℝ => specimen x i j) := by
  have h : Continuous (ULift.down : ULift.{u} ℝ → ℝ) := continuous_induced_dom
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact h
  · exact h.neg
  · exact continuous_const

private theorem specimen_odd (x : ULift.{u} ℝ) : specimen (-x) = -specimen x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specimen]

private theorem specimen_skew (x : ULift.{u} ℝ) : (specimen x)ᵀ = -specimen x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [specimen, Matrix.transpose_apply]

private theorem specimen_det (x : ULift.{u} ℝ) : (specimen x).det = x.down ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [specimen, pow_two]

private theorem determinantRejectedLaw : ¬ determinantArena.{u}.Law determinantRejected := by
  intro h
  have hm : Odd (1 : ℕ) := ⟨0, rfl⟩
  obtain ⟨f, _, hodd, hsingular⟩ :=
    h hm specimen specimen_continuous specimen_odd specimen_skew
  have hf : f 0 = 0 := by
    have hn := hodd 0
    rw [neg_zero] at hn
    linarith
  have hz := hsingular 0 hf
  change (specimen (0 : ULift.{u} ℝ)).det + 1 = 0 at hz
  norm_num [specimen_det] at hz

private theorem determinantDependence :
    ObservationalDependence determinantSignature.{u} determinantActual := by
  intro role
  refine ⟨⟨1, ULift.{u} ℝ, specimen⟩, 0, 1, ?_⟩
  change (specimen (0 : ULift.{u} ℝ)).det ≠ (specimen (1 : ULift.{u} ℝ)).det
  norm_num [specimen_det]

def determinantSource : Registration determinantArena.{u}
    (type_of% @exists_continuous_odd_of_skewFamily.{u}) where
  actual := determinantActual
  bridge := Iff.rfl
  variation := ⟨@exists_continuous_odd_of_skewFamily.{u},
    determinantRejected, determinantRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨determinantRejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl,
        determinantRejectedLaw⟩
    · intro e
      exact nomatch e
  dependence := determinantDependence

def determinantRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_continuous_odd_of_skewFamily.{u}) (Realization determinantSignature.{u})
      Unit Unit := {
  unitName := `Reg.D5.S3.QuadraticForms.SignedSkewPolynomial.determinantUnit
  realizationName := `Reg.D5.S3.QuadraticForms.SignedSkewPolynomial.determinantSource
  realizationSource := none
  generated := false
  arena := .source ⟨determinantArena.{u}⟩
  objectArena := .source ⟨determinantArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source determinantArena.{u} ⟨determinantSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature.{u}
    (fun _ p x => (p.2.2 x).det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.SignedSkewPolynomial
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.QuadraticForms.SignedSkewPolynomial
