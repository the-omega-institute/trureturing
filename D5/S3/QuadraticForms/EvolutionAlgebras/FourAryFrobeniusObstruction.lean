/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim
   digest: A four-ary algebra over the three-element field has no evolution embedding. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution

/-!
The four-ary characteristic-three obstruction for Costoya–Fernández Ouaridi–Viruel,
Question 4.7 (arXiv:2609.32784v1), also asked in Survey Question 43
(arXiv:2610.22248v1). The target identity is the Frobenius exchange
condition of Randriambololona, Appendix A.5, specialized by the general finite-field
obstruction at field size three and arity four.
-/

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.FourAryFrobeniusObstruction

open D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution

/-- The unrestricted arity claim over fields of characteristic different from two,
with fixed universe levels for the carrier and basis index of the target. -/
def claim : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (μ : Product K m V), IsSymmetric μ →
        ∃ (E : Type 1) (_ : AddCommGroup E) (_ : Module K E) (ν : Product K m E),
          IsSymmetric ν ∧
          (∃ (ι : Type 2) (b : Module.Basis ι K E), IsNaturalBasis ν b) ∧
          ∃ f : V →ₗ[K] E, Function.Injective f ∧ PreservesProduct μ ν f

theorem result : ¬ claim := by
  intro h
  have hchar : (2 : ZMod 3) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 3) < 4 := by simp [ZMod.card]
  obtain ⟨_, hsym, _, _, hno⟩ := finite_field_obstruction.{0, 1, 2} hcard
  obtain ⟨E, _, _, ν, _, ⟨ι, b, hnat⟩, f, hf, hmul⟩ :=
    h 4 (by decide) (ZMod 3) hchar (Fin 2 → ZMod 3) (oneSecondProduct 4) hsym
  exact hno hnat f hf hmul

end D5.S3.QuadraticForms.EvolutionAlgebras.FourAryFrobeniusObstruction
