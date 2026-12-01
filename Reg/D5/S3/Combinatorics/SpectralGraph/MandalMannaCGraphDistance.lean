import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance

open _root_.D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
open _root_.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix Polynomial
open scoped Classical

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => List ℕ) (fun _ => ℚ[X])

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ (alpha : List ℕ), 2 ≤ alpha.length → (∀ x ∈ alpha, 0 < x) →
      let a : Fin alpha.length → ℕ := fun i => alpha[i]
      let c : ℕ → ℚ := fun i => cNat alpha.length i
      let r : ℕ → ℚ := fun i => rNat alpha.length i
      (cGraph alpha).Connected ∧
      (∀ u v : Vertices alpha.reverse,
        (cGraph alpha).dist u v = blockDistance a (cNat alpha.length) (rNat alpha.length)
          (chronologicalCoordinates alpha u) (chronologicalCoordinates alpha v)) ∧
      (∀ i j : Fin alpha.length, Q a c r i j =
        if i = j then ((a i : ℚ) - 1) * c i.val else (a j : ℚ) * r (max i.val j.val)) ∧
      (Q a c r).charpoly = quotientP alpha ∧
      R.readout () () alpha = quotientP alpha * localP alpha ∧
      ((∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance alpha)) x →
        ∃ k : ℤ, x = (k : ℝ)) ↔ quotientP alpha ∣ lattice (orderBound alpha) alpha.length)) ∧
    (∀ (a : ℕ), (cGraph [a]).Connected →
      R.readout () () [a] = X ∧
      (∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (realDistance [a])) x →
        ∃ k : ℤ, x = (k : ℝ)))

private def actual : Realization signature :=
  realize signature (fun _ _ alpha => (nativeDistance alpha).charpoly) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬arena.Law rejected := by
  intro law
  have h := (law.1 [1, 1] (by decide) (by simp)).2.2.2.2.1
  have hfactor := (registered_result.1 [1, 1] (by decide) (by simp)).2.2.2.2.1
  exact (Matrix.charpoly_monic _).ne_zero (hfactor.trans h.symm)

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), [1, 1], [1, 1, 1], fun h => ?_⟩
  have hdegree := congrArg Polynomial.natDegree h
  rw [actual, realize] at hdegree
  change ((nativeDistance [1, 1]).charpoly.natDegree =
    (nativeDistance [1, 1, 1]).charpoly.natDegree) at hdegree
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdegree
  contradiction

def family : Registration arena (type_of% @registered_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨registered_result, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@registered_result) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance.registered_result "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ alpha => (nativeDistance alpha).charpoly)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
