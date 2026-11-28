import Reg.Support.DependentFamily
import D5.S3.Geometry.FixedCarrierGramRank.Rotation
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-! Dependent family evidence for the integrality of the trace of a finite-order rotation. -/

namespace Reg.Support.FixedCarrierGramRank.RotationTrace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ R : Type u, Σ _ : CommRing R, Σ _ : R, R
  State p := QuadraticAlgebra p.1 p.2.2.1 p.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z)
    (fun e => nomatch e)

private def twiceReal : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => letI := p.2.1; 2 * z.re) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let a : ULift.{u} ℚ := ⟨-13 / 16⟩
  let b : ULift.{u} ℚ := ⟨1 / 2⟩
  refine ⟨⟨ULift.{u} ℚ, inferInstance, a, b⟩, 1, QuadraticAlgebra.omega, ?_⟩
  intro h
  have hdown := congrArg ULift.down h
  change (QuadraticAlgebra.trace (1 : QuadraticAlgebra (ULift.{u} ℚ) a b)).down =
    (QuadraticAlgebra.trace (QuadraticAlgebra.omega : QuadraticAlgebra (ULift.{u} ℚ) a b)).down
    at hdown
  rw [QuadraticAlgebra.trace_one, QuadraticAlgebra.trace_omega] at hdown
  change (2 : ℚ) = 1 / 2 at hdown
  norm_num at hdown

abbrev arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature.{u}
  Law A := ∀ {R : Type u} [inst : CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b), IsOfFinOrder z →
      IsIntegral ℤ (A.readout () ⟨R, inst, a, b⟩ z)

private theorem isIntegral_trace_of_isOfFinOrderRejected :
    ¬ arena.{u}.Law twiceReal := by
  intro law
  -- The sixth root of unity z has trace 1 and twice its real part is 1/2.
  let z : QuadraticAlgebra (ULift.{u} ℚ) ⟨-13 / 16⟩ ⟨1 / 2⟩ := ⟨⟨1 / 4⟩, ⟨1⟩⟩
  have hz : IsOfFinOrder z :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, by decide +kernel⟩
  have hi := map_isIntegral_int (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) (law z hz)
  change IsIntegral ℤ (2 * (1 / 4 : ℚ)) at hi
  norm_num at hi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (k : ℚ) = 1 / 2 at hk
  have hden : (1 / 2 : ℚ).den ≠ 1 := by decide +kernel
  exact hden (hk ▸ Rat.den_intCast k)

def family :
    Registration arena.{u}
      (type_of% @isIntegral_trace_of_isOfFinOrder.{u}) where
  actual := realize signature.{u}
    (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z) (fun e => nomatch e)
  bridge := Iff.rfl
  variation :=
    ⟨@isIntegral_trace_of_isOfFinOrder, twiceReal, isIntegral_trace_of_isOfFinOrderRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨twiceReal, ?_, rfl, isIntegral_trace_of_isOfFinOrderRejected⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

end
end Reg.Support.FixedCarrierGramRank.RotationTrace
