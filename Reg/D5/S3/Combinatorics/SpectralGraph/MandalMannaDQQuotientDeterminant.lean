import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix Polynomial
open scoped BigOperators Matrix

namespace Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant

set_option autoImplicit false

noncomputable section

abbrev rationalSignature := Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℕ → ℕ) (fun _ => ℕ → ℚ) (fun _ => ℚ[X])

abbrev rationalArena : Arena where
  signature := rationalSignature
  Law R := ∀ (n : ℕ) (α : ℕ → ℕ) (T : ℕ → ℚ) (_hα : ∀ i < n, 0 < α i),
    let b := normalizedDiagonal α T
    let d := diagonalWeight n b (fun i => C (r i))
    let s := edgeWeight b (fun i => C (r i))
    R.readout () ⟨n, α⟩ T = (∏ i : Fin n, C (α i.val : ℚ)) * matchingSum n d s ∧
    matchingSum n d s = continuant d s n

abbrev sourceSignature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun n => Fin n → ℕ) (fun _ => ℚ[X])

abbrev sourceArena : Arena where
  signature := sourceSignature
  Law R := ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
    (α : Fin n → ℕ) (_hα : ∀ i, 0 < α i),
    let a := blockSizes α
    let T := transmission n a
    let b := normalizedDiagonal a T
    let d := diagonalWeight n b (fun i => C (r i))
    let s := edgeWeight b (fun i => C (r i))
    R.readout () n α = (∏ i : Fin n, C (α i : ℚ)) * matchingSum n d s ∧
    matchingSum n d s = continuant d s n

private def rationalActual : Realization rationalSignature :=
  realize rationalSignature (fun _ p T =>
    ((X : ℚ[X]) • (1 : Matrix (Fin p.1) (Fin p.1) ℚ[X]) - quotient p.1 p.2 T).det)
    (fun e => nomatch e)

private def sourceActual : Realization sourceSignature :=
  realize sourceSignature (fun _ n α =>
    ((X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) -
      quotient n (blockSizes α) (transmission n (blockSizes α))).det)
    (fun e => nomatch e)

private def rationalRejected : Realization rationalSignature :=
  realize rationalSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def sourceRejected : Realization sourceSignature :=
  realize sourceSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rationalRejected_fails : ¬ rationalArena.Law rationalRejected := by
  intro law
  have pos : ∀ i < 0, 0 < (fun _ : ℕ => 1) i := by simp
  have h := (law 0 (fun _ => 1) (fun _ => 0) pos).1.trans
    (quotient_det_matching 0 (fun _ => 1) (fun _ => 0) pos).1.symm
  change (0 : ℚ[X]) = (show Matrix (Fin 0) (Fin 0) ℚ[X] from _).det at h
  simpa using h

private theorem rationalDepends : ObservationalDependence rationalSignature rationalActual := by
  intro role
  refine ⟨⟨1, fun _ => 1⟩, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  have he := congrArg (Polynomial.eval (0 : ℚ)) h
  simpa [rationalActual, realize, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.smul_apply, quotient] using he

private theorem sourceDet_eval_zero (a : ℕ) :
    Polynomial.eval (0 : ℚ) (sourceActual.readout () 2 (fun _ => a)) =
      (3 * (a : ℚ) - 2) * (5 * (a : ℚ) - 4) - (a : ℚ) ^ 2 := by
  simp [sourceActual, realize, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, quotient, transmission, blockSizes,
    c, r, Finset.sum_range_succ]
  ring

private theorem sourceRejected_fails : ¬ sourceArena.Law sourceRejected := by
  intro law
  have pos : ∀ _ : Fin 2, 0 < (1 : ℕ) := by decide
  have h := (law 2 (by decide) (by decide) (fun _ => 1) pos).1.trans
    (result 2 (by decide) (by decide) (fun _ => 1) pos).1.symm
  change (1 : ℚ[X]) = sourceActual.readout () 2 (fun _ => 1) at h
  have he := congrArg (Polynomial.eval (0 : ℚ)) h
  norm_num [sourceDet_eval_zero] at he

private theorem sourceDepends : ObservationalDependence sourceSignature sourceActual := by
  intro role
  cases role
  refine ⟨2, (fun _ => 1), (fun _ => 2), fun h => ?_⟩
  have he := congrArg (Polynomial.eval (0 : ℚ)) h
  norm_num [sourceDet_eval_zero] at he

def rationalFamily : Registration rationalArena (type_of% @quotient_det_matching) where
  actual := rationalActual
  bridge := Iff.rfl
  variation := ⟨quotient_det_matching, rationalRejected, rationalRejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rationalRejected_fails
  dependence := rationalDepends

def sourceFamily : Registration sourceArena (type_of% @result) where
  actual := sourceActual
  bridge := Iff.rfl
  variation := ⟨result, sourceRejected, sourceRejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sourceRejected_fails
  dependence := sourceDepends

def rationalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quotient_det_matching) (Realization rationalSignature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.quotient_det_matching "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.rationalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rationalArena⟩
  objectArena := .source ⟨rationalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rationalArena ⟨rationalFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize rationalSignature (fun _ p T =>
    ((X : ℚ[X]) • (1 : Matrix (Fin p.1) (Fin p.1) ℚ[X]) - quotient p.1 p.2 T).det)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sourceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization sourceSignature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.result "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.sourceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sourceArena⟩
  objectArena := .source ⟨sourceArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sourceArena ⟨sourceFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sourceSignature (fun _ n α =>
    ((X : ℚ[X]) • (1 : Matrix (Fin n) (Fin n) ℚ[X]) -
      quotient n (blockSizes α) (transmission n (blockSizes α))).det)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

section GenericMatching


universe u

private abbrev genericSignature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ R : Type u, Σ _ : CommRing R, Σ _ : ℕ, ℕ → R
  State p := ℕ → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def genericRejected : Realization genericSignature.{u} :=
  realize genericSignature (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

private abbrev matchingArena : Arena.{u + 1, u, 0, u, 0} where
  signature := genericSignature
  Law A := ∀ {R : Type u} [ring : CommRing R] (n : ℕ) (d s : ℕ → R),
    matchingSum n d s = A.readout () ⟨R, ring, n, s⟩ d

private def matchingActual : Realization genericSignature.{u} :=
  realize genericSignature (fun _ p d => letI := p.2.1; continuant d p.2.2.2 p.2.2.1)
    (fun e => nomatch e)

private theorem genericSensitivity (A : Arena.{u + 1, u, 0, u, 0})
    (hS : A.signature = genericSignature.{u}) (actual bad : Realization A.signature)
    (hbad : ¬ A.Law bad) : Sensitivity A actual := by
  obtain ⟨sig, law⟩ := A
  cases hS
  exact ⟨fun i => ⟨bad, fun j h => (h (Subsingleton.elim _ _)).elim,
    (funext fun e => nomatch e), hbad⟩, fun e => nomatch e⟩

private theorem matchingRejects : ¬ matchingArena.{u}.Law genericRejected := by
  intro h
  have hr := @h (ULift.{u} ℤ) _ 0 0 0
  have hc := @matchingSum_eq_continuant (ULift.{u} ℤ) _ 0 0 0
  exact zero_ne_one (hr.symm.trans hc)

def matchingFamily : Registration matchingArena.{u} (type_of% @matchingSum_eq_continuant.{u}) where
  actual := matchingActual
  bridge := Iff.rfl
  variation := ⟨matchingSum_eq_continuant, genericRejected, matchingRejects⟩
  sensitivity := genericSensitivity _ rfl _ _ matchingRejects
  dependence := by
    intro role
    refine ⟨⟨ULift.{u} ℤ, inferInstance, 1, 0⟩, 0, 1, ?_⟩
    exact zero_ne_one


def matchingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@matchingSum_eq_continuant.{u}) (Realization genericSignature.{u}) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.matchingSum_eq_continuant "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant.matchingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨matchingArena.{u}⟩
  objectArena := .source ⟨matchingArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source matchingArena.{u} ⟨matchingFamily.{u}⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize genericSignature
    (fun _ p d => letI := p.2.1; continuant d p.2.2.2 p.2.2.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GenericMatching

end
end Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant
