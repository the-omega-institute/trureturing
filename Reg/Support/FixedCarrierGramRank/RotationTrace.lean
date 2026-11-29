import Reg.Support.DependentFamily
import D5.S3.Geometry.FixedCarrierGramRank.Rotation
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-! Dependent family evidence for the relative integrality criterion for quadratic algebras. -/

namespace Reg.Support.FixedCarrierGramRank.RotationTrace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

abbrev signature.{u} : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ R : Type u, Σ _ : CommRing R, Σ _ : R, R
  State p := QuadraticAlgebra p.1 p.2.2.1 p.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z)
    (fun e => nomatch e)

private def twiceReal.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => letI := p.2.1; 2 * z.re) (fun e => nomatch e)

theorem dependence.{u} : ObservationalDependence signature.{u} actual := by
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

abbrev arena.{v, u} : Arena.{u + 1, u, 0, u, 0} where
  signature := signature.{u}
  Law F := ∀ {A : Type v} [CommRing A] {R : Type u} [inst : CommRing R] [Algebra A R]
    {a b : R} (z : QuadraticAlgebra R a b),
    IsIntegral A z ↔ IsIntegral A (F.readout () ⟨R, inst, a, b⟩ z) ∧
      IsIntegral A (QuadraticAlgebra.norm z)

private theorem twiceReal_rejected.{v, u} : ¬ arena.{v, u}.Law twiceReal := by
  intro law
  -- Here z⁶ = 1, the trace is 1, and twice the real part is 1/2.
  let z : QuadraticAlgebra (ULift.{u} ℚ) ⟨-13 / 16⟩ ⟨1 / 2⟩ := ⟨⟨1 / 4⟩, ⟨1⟩⟩
  have hp : z ^ (6 : ℕ) = 1 := by decide +kernel
  let e : ℤ ≃+* ULift.{v} ℤ := ULift.ringEquiv.symm
  let : Algebra (ULift.{v} ℤ) (ULift.{u} ℚ) :=
    ((algebraMap ℤ (ULift.{u} ℚ)).comp e.symm.toRingHom).toAlgebra
  have hz : IsIntegral (ULift.{v} ℤ) z :=
    IsIntegral.of_pow (by decide : 0 < 6) (hp ▸ isIntegral_one)
  have hi := (law z |>.mp hz).1
  have hi' := (e.isIntegral_iff (Subsingleton.elim _ _) _).mpr hi
  have hrat := map_isIntegral_int (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) hi'
  change IsIntegral ℤ (2 * (1 / 4 : ℚ)) at hrat
  norm_num at hrat
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  change (k : ℚ) = 1 / 2 at hk
  have hden : (1 / 2 : ℚ).den ≠ 1 := by decide +kernel
  exact hden (hk ▸ Rat.den_intCast k)

theorem variation.{v, u} : Variation arena.{v, u} actual :=
  ⟨@isIntegral_iff_trace_norm.{v, u}, twiceReal, twiceReal_rejected⟩

theorem sensitivity.{v, u} : Sensitivity arena.{v, u} actual := by
  constructor
  · intro i
    refine ⟨twiceReal, ?_, rfl, twiceReal_rejected⟩
    intro j h
    exact (h (Subsingleton.elim _ _)).elim
  · intro e
    exact nomatch e

end
end Reg.Support.FixedCarrierGramRank.RotationTrace
