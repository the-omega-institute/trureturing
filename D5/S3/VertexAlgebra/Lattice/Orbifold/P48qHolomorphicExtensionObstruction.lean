/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48qHolomorphicExtensionObstruction
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/P48qHolomorphicExtensionObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sector-compatible integral extensions for P48q have weight-two dimension at least two. -/

import D5.S3.FiniteGroups.CosetActions.TwistedGradedCorner
import D5.S3.FiniteGroups.TwistedFixedCosetSections
import D5.S3.VertexAlgebra.Lattice.Orbifold.InducedVacuumBranching
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFiniteActionObstruction
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qIntegralChargeAction
import OmegaMath.LinearAlgebra.Eigenspace.Intertwining
import OmegaBuild.Commands

/-!
The extension realization enters through a weight-two-preserving inclusion of
the actual fixed states and conformal inclusions of nonzero cubic branches.
For the identity branch, the linear equivalence
`InducedVacuumBranching.evaluate` identifies the induced-vacuum multiplicity
space with the fixed states, and `InducedVacuumBranching.evaluate_mem_grade_iff`
identifies their grades for a grading-preserving action. A realization of that
branch supplies the fixed-state inclusion via inverse evaluation.

The finite graded algebra comparison recovers the vacuum subgroup from the
neutral algebra and detects the occupied cubic degrees. Inverse evaluation
at the identity-coset idempotent then transports the neutral branching
inclusion to the fixed lattice states. The cubic branch uses a conformal map
from the extension to the twisted module, as in induction adjunction.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qHolomorphicExtensionObstruction

open FiniteGroups.FixedCosetBranching (ConjugatingElements)
open FiniteGroups.CosetActions.TwistedGradedCorner
  (exists_coset_algEquiv_and_finrank_grade_eq_card_fixedBy)
open FiniteGroups.TwistedFixedCosetSections
  (degreeSections exists_section_identity_support transportOfCochain)
open ExtremalC48 (SL47)
open HalfFockSpectralFiberSource (actualInverse actualInverse_left)
open InducedVacuumBranching (neutralRep evaluateNeutral evaluateNeutral_mem_grade_iff)
open LatticeActualConformalState (omega)
open LatticeGeneratingFieldLocality (Carrier Charge bilinear)
open LatticePositiveEnergy (grade)
open DiagonalCharacterConjugacy (PreservesModes)
open P48qFiniteActionObstruction (p48q_finite_action_obstruction)
open P48qGramCertificate (gram_inverse_certificate)
open P48qIntegralChargeAction (realization realization_injective realization_preserves_bilinear)
open P48qOrderThreeSpectrumTransport (CubicTwistedModuleLaw conformalZeroMode)
open P48qTwistedChargeAction (lattice)
open scoped VertexOperator

open private grade_preserved from
  D5.S3.VertexAlgebra.Lattice.Automorphisms.ConformalGroundTransport

universe u v

local notation "V" => Carrier lattice
local notation "latticeRep(" U ")" =>
  MonoidHom.comp LinearEquiv.automorphismGroup.toLinearMapMonoidHom U
local notation "fixedStates(" U ", " K ")" =>
  Representation.invariants (MonoidHom.comp (latticeRep(U)) (Subgroup.subtype K))

/-- The conformal data of a realized cubic branch. The field uses the actual
lattice states and satisfies the cubic vacuum, residue, Borcherds and translation
laws. Its chosen submodule is stable under the field's conformal zero mode. -/
structure CubicSectorRealization (lift : V ≃ₗ[ℂ] V) {W : Type v}
    [AddCommGroup W] [Module ℂ W] (L_W : Module.End ℂ W) where
  space : Type u
  [spaceAdd : AddCommGroup space]
  [spaceModule : Module ℂ space]
  field : V →ₗ[ℂ] VertexOperator ℂ space
  fieldLaw : CubicTwistedModuleLaw lift field
  lower : ℝ
  lowerBound : ∀ (r : ℂ) (x : space), x ≠ 0 →
    conformalZeroMode field x = r • x → lower ≤ r.re
  finiteWeight : ∀ r : ℂ, FiniteDimensional ℂ ((conformalZeroMode field).eigenspace r)
  branch : Submodule ℂ space
  nonzero : branch ≠ ⊥
  stable : ∀ x ∈ branch, conformalZeroMode field x ∈ branch
  inclusion : branch →ₗ[ℂ] W
  injective : Function.Injective inclusion
  intertwines : ∀ x : branch,
    inclusion (LinearMap.restrict (conformalZeroMode field) stable x) = L_W (inclusion x)

private theorem two_le_finrank_of_fixed_weight_two
    {G : Type*} [Group G] (K : Subgroup G) (U : G →* (V ≃ₗ[ℂ] V))
    {W : Type v} [AddCommGroup W] [Module ℂ W] (L_W : Module.End ℂ W)
    [FiniteDimensional ℂ (L_W.eigenspace (2 : ℂ))]
    (vacuumInclusion : fixedStates(U, K) →ₗ[ℂ] W)
    (hVacuumInjective : Function.Injective vacuumInclusion)
    (hVacuumWeight : ∀ x : fixedStates(U, K), (x : V) ∈ grade lattice 2 →
      vacuumInclusion x ∈ L_W.eigenspace (2 : ℂ))
    (q : Fin 2 → V) (hGrade : ∀ i, q i ∈ grade lattice 2)
    (hFixed : ∀ (k : K) i, U k (q i) = q i) (hIndependent : LinearIndependent ℂ q) :
    2 ≤ Module.finrank ℂ (L_W.eigenspace (2 : ℂ)) := by
  let qFixed (i : Fin 2) : fixedStates(U, K) := ⟨q i, fun k => hFixed k i⟩
  have hFixedIndependent : LinearIndependent ℂ qFixed :=
    LinearIndependent.of_comp fixedStates(U, K).subtype hIndependent
  let qImage (i : Fin 2) : L_W.eigenspace (2 : ℂ) :=
    ⟨vacuumInclusion (qFixed i), hVacuumWeight (qFixed i) (hGrade i)⟩
  have hImageIndependent : LinearIndependent ℂ qImage := by
    apply LinearIndependent.of_comp (L_W.eigenspace (2 : ℂ)).subtype
    exact hFixedIndependent.map' vacuumInclusion (LinearMap.ker_eq_bot.mpr hVacuumInjective)
  simpa only [Fintype.card_fin] using hImageIndependent.fintype_card_le_finrank

/-- A sector-compatible extension realization for the actual P48q lattice
action has at least two weight-two states. The target is spanned by its integer
eigenspaces, and only its weight-two eigenspace is assumed finite-dimensional.
The cubic premise is triggered by a nonzero degree section for the specified
ambient cocycle and subgroup trivializing cochain. -/
theorem p48q_holomorphic_extension_obstruction
    (realization : Additive SL47 →+ AddAut (Charge lattice))
    (hFaithful : Function.Injective realization)
    (hIsometry : ∀ s : Additive SL47, ∀ a b,
      bilinear lattice (realization s a) (realization s b) = bilinear lattice a b)
    (hExhaustive : ∀ s : AddAut (Charge lattice),
      (∀ a b, bilinear lattice (s a) (s b) = bilinear lattice a b) → ∃ k, realization k = s)
    {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (U : G →* (V ≃ₗ[ℂ] V))
    (hU : Function.Injective U) (hMode : ∀ g, PreservesModes lattice (U g))
    (hOmega : ∀ g, U g (omega lattice (actualInverse lattice)) =
      omega lattice (actualInverse lattice))
    (α : G → G → G → ℂˣ) (γ : K → K → ℂˣ)
    (hNormalized : ∀ a b c, (a = 1 ∨ b = 1 ∨ c = 1) → α a b c = 1)
    (hCocycle : ∀ a b c d, α b c d * α a (b * c) d * α a b c =
      α (a * b) c d * α a b (c * d))
    (hCochainNormalized : ∀ a b : K, (a = 1 ∨ b = 1) → γ a b = 1)
    (hRestricted : ∀ a b c : K, α a b c = γ b c * γ a (b * c) / (γ (a * b) c * γ a b))
    {W : Type v} [AddCommGroup W] [Module ℂ W] (L_W : Module.End ℂ W)
    (hGraded : (⨆ n : ℤ, L_W.eigenspace (n : ℂ)) = ⊤)
    [FiniteDimensional ℂ (L_W.eigenspace (2 : ℂ))]
    (vacuumInclusion : fixedStates(U, K) →ₗ[ℂ] W)
    (hVacuumInjective : Function.Injective vacuumInclusion)
    (hVacuumWeight : ∀ x : fixedStates(U, K), (x : V) ∈ grade lattice 2 →
      vacuumInclusion x ∈ L_W.eigenspace (2 : ℂ))
    (hCubic : ∀ g : G, orderOf g = 3 →
      (∃ f : degreeSections (transportOfCochain (g := g) α γ hNormalized hCocycle
        hCochainNormalized hRestricted), f ≠ 0) →
      Nonempty (CubicSectorRealization.{u, v} (U g) L_W)) :
    2 ≤ Module.finrank ℂ (L_W.eigenspace (2 : ℂ)) := by
  obtain ⟨_, _, _, hDichotomy⟩ :=
    p48q_finite_action_obstruction.{u} realization hFaithful hIsometry hExhaustive
      (U.comp K.subtype) (hU.comp Subtype.val_injective)
      (fun k => hMode k) (fun k => hOmega k)
  rcases hDichotomy with ⟨q, hGrade, hFixed, hIndependent⟩ | ⟨k, hOrder, _, hSpectrum⟩
  · exact two_le_finrank_of_fixed_weight_two K U L_W vacuumInclusion hVacuumInjective
      hVacuumWeight q hGrade hFixed hIndependent
  · let g : G := k
    have hg : g ∈ K := k.property
    have hOrderG : orderOf g = 3 :=
      (orderOf_injective K.subtype Subtype.val_injective k).trans hOrder
    let transport := transportOfCochain (g := g) α γ hNormalized hCocycle
      hCochainNormalized hRestricted
    obtain ⟨f, hSupport⟩ := exists_section_identity_support transport hg
    let identityLift : ConjugatingElements K g :=
      ⟨1, by simpa only [inv_one, one_mul, mul_one] using hg⟩
    have hNonzero : f ≠ 0 := by
      have hAtIdentity := (hSupport identityLift).mpr rfl
      intro hf
      exact hAtIdentity (congrArg (fun s : degreeSections transport => s.val identityLift) hf)
    obtain ⟨sector⟩ := hCubic g hOrderG ⟨f, hNonzero⟩
    let _ := sector.spaceAdd
    let _ := sector.spaceModule
    let L : Module.End ℂ sector.branch :=
      LinearMap.restrict (conformalZeroMode sector.field) sector.stable
    have hNoEigenvalue (n : ℤ) : ¬ L.HasEigenvalue (n : ℂ) := by
      intro hEigenvalue
      obtain ⟨x, hx⟩ := hEigenvalue.exists_hasEigenvector
      have hxNonzero : (x : sector.space) ≠ 0 := fun h =>
        (Module.End.hasEigenvector_iff.mp hx).2 (Subtype.ext h)
      have hxEigen :
          conformalZeroMode sector.field (x : sector.space) = (n : ℂ) • (x : sector.space) := by
        simpa only [L, LinearMap.coe_restrict_apply, Submodule.coe_smul] using
          congrArg (fun y : sector.branch => (y : sector.space)) hx.apply_eq_smul
      exact (hSpectrum sector.space sector.field sector.fieldLaw sector.lower sector.lowerBound
        sector.finiteWeight (n : ℂ) x hxNonzero hxEigen).2.2 n rfl
    have hVanish := Omega.LinearAlgebra.eq_zero_of_injective_intertwiner_of_no_eigenvalue
      L L_W (fun n : ℤ => (n : ℂ)) hGraded hNoEigenvalue
      sector.inclusion sector.injective sector.intertwines
    obtain ⟨x, hx, hxNonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot sector.nonzero
    exact (hxNonzero
      (congrArg (fun y : sector.branch => (y : sector.space)) (hVanish ⟨x, hx⟩))).elim

#print axioms p48q_holomorphic_extension_obstruction

open scoped Classical in
/-- The finite extension algebra determines the vacuum subgroup and occupied degrees
from its regular trace. A single graded inclusion of the neutral multiplicity
space embeds the fixed weight-two states for the resulting subgroup. An occupied
order-three degree supplies a conformal map to an actual cubic twisted module. -/
theorem p48q_holomorphic_extension_obstruction_of_regular_trace
    (hExhaustive : ∀ s : AddAut (Charge lattice),
      (∀ a b, bilinear lattice (s a) (s b) = bilinear lattice a b) → ∃ k, realization k = s)
    {G : Type*} [Group G] [Fintype G]
    (U : G →* (V ≃ₗ[ℂ] V))
    (hU : Function.Injective U) (hMode : ∀ g, PreservesModes lattice (U g))
    (hOmega : ∀ g, U g (omega lattice (actualInverse lattice)) =
      omega lattice (actualInverse lattice))
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (grading : G → Submodule ℂ B) (μ : B →ₗ[ℂ] B →ₗ[ℂ] B)
    (α : G → G → G → ℂˣ)
    (decomposition : DirectSum.IsInternal grading)
    (dimension : Module.finrank ℂ B = Fintype.card G)
    (mul_mem : ∀ {g h : G} {a b : B}, a ∈ grading g → b ∈ grading h → μ a b ∈ grading (g * h))
    (trace_pairing : ∀ a : B, a ≠ 0 → ∃ b : B, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0)
    (twisted_assoc : ∀ {g h k : G} {a b c : B},
      a ∈ grading g → b ∈ grading h → c ∈ grading k →
        (α g h k : ℂ) • μ (μ a b) c = μ a (μ b c))
    (normalized : ∀ g h k : G, g = 1 ∨ h = 1 ∨ k = 1 → α g h k = 1)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (neutral : A ≃ₗ[ℂ] grading 1)
    (neutral_mul : ∀ a b : A, (neutral (a * b) : B) = μ (neutral a : B) (neutral b : B))
    (neutral_one : ∀ b : B, μ (neutral 1 : B) b = b)
    (ρ : G →* (A ≃ₐ[ℂ] A))
    (hScalar : ∀ a : A, (∀ g : G, ρ g a = a) → ∃ z : ℂ, a = algebraMap ℂ A z)
    (hCommute : ∀ (a : A) {g : G} {b : B}, b ∈ grading g →
      μ (neutral a : B) b = μ b (neutral a : B))
    (hBraiding : ∀ (a : A) {g : G} {b : B}, b ∈ grading g →
      μ b (neutral a : B) = μ (neutral (ρ g a) : B) b)
    {W : Type v} [AddCommGroup W] [Module ℂ W] (L_W : Module.End ℂ W)
    (hGraded : (⨆ n : ℤ, L_W.eigenspace (n : ℂ)) = ⊤)
    [FiniteDimensional ℂ (L_W.eigenspace (2 : ℂ))]
    (neutralInclusion : ((neutralRep ρ).ρ.IntertwiningMap (latticeRep(U))) →ₗ[ℂ] W)
    (hNeutralInjective : Function.Injective neutralInclusion)
    (hNeutralWeight : ∀ f, (∀ a : A, f a ∈ grade lattice 2) →
      neutralInclusion f ∈ L_W.eigenspace (2 : ℂ))
    (hCubic : ∀ g : G, orderOf g = 3 → grading g ≠ ⊥ →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
        (field : V →ₗ[ℂ] VertexOperator ℂ M) (lower : ℝ),
        CubicTwistedModuleLaw (U g) field ∧
        (∀ (r : ℂ) (x : M), x ≠ 0 → conformalZeroMode field x = r • x → lower ≤ r.re) ∧
        (∀ r : ℂ, FiniteDimensional ℂ ((conformalZeroMode field).eigenspace r)) ∧
        ∃ f : W →ₗ[ℂ] M, f ≠ 0 ∧ ∀ w, conformalZeroMode field (f w) = f (L_W w)) :
    2 ≤ Module.finrank ℂ (L_W.eigenspace (2 : ℂ)) := by
  obtain ⟨H, coord, hCoord, hDegrees⟩ :=
    exists_coset_algEquiv_and_finrank_grade_eq_card_fixedBy
      decomposition dimension mul_mem trace_pairing twisted_assoc normalized
      neutral neutral_mul neutral_one ρ hScalar hCommute hBraiding
  obtain ⟨_, _, _, hDichotomy⟩ :=
    p48q_finite_action_obstruction.{u} realization realization_injective
      realization_preserves_bilinear hExhaustive
      (U.comp H.subtype) (hU.comp Subtype.val_injective)
      (fun h => hMode h) (fun h => hOmega h)
  rcases hDichotomy with ⟨q, hQuadraticGrade, hFixed, hIndependent⟩ | ⟨k, hOrder, _, hSpectrum⟩
  · have hGrade (g : G) (n : ℤ) (x : V) (hx : x ∈ grade lattice n) :
        latticeRep(U) g x ∈ grade lattice n :=
      grade_preserved lattice (actualInverse lattice)
        (actualInverse_left lattice (Matrix.isUnit_det_of_left_inverse gram_inverse_certificate))
        (U g) (fun a m b => hMode g a b m) (hOmega g) n x hx
    let evaluation := evaluateNeutral lattice H (latticeRep(U)) ρ coord hCoord
    let inclusion := neutralInclusion.comp evaluation.symm.toLinearMap
    have hWeight (x : fixedStates(U, H)) (hx : (x : V) ∈ grade lattice 2) :
        inclusion x ∈ L_W.eigenspace (2 : ℂ) := by
      apply hNeutralWeight (evaluation.symm x)
      apply (evaluateNeutral_mem_grade_iff lattice H (latticeRep(U)) ρ coord hCoord
        hGrade (evaluation.symm x) 2).mp
      change (evaluation (evaluation.symm x) : V) ∈ grade lattice 2
      simpa only [LinearEquiv.apply_symm_apply] using hx
    exact two_le_finrank_of_fixed_weight_two H U L_W inclusion
      (hNeutralInjective.comp evaluation.symm.injective) hWeight q hQuadraticGrade hFixed hIndependent
  · let g : G := k
    have hOrderG : orderOf g = 3 :=
      (orderOf_injective H.subtype Subtype.val_injective k).trans hOrder
    have hOccupied : grading g ≠ ⊥ := (hDegrees g).2.1.mpr
      ⟨1, by simpa only [inv_one, one_mul, mul_one] using k.property⟩
    obtain ⟨M, _, _, field, lower, hLaw, hLower, hFinite, f, hf, hIntertwines⟩ :=
      hCubic g hOrderG hOccupied
    have hSpanLe : (⨆ n : ℤ, L_W.eigenspace (n : ℂ)) ≤ LinearMap.ker f := by
      refine iSup_le fun n w hw => ?_
      rw [LinearMap.mem_ker]
      by_contra hNonzero
      have hEigen : conformalZeroMode field (f w) = (n : ℂ) • f w := by
        rw [hIntertwines, Module.End.mem_eigenspace_iff.mp hw, map_smul]
      exact (hSpectrum M field hLaw lower hLower hFinite (n : ℂ) (f w) hNonzero hEigen).2.2 n rfl
    rw [hGraded] at hSpanLe
    exact (hf (LinearMap.ker_eq_top.mp (top_unique hSpanLe))).elim

#print axioms p48q_holomorphic_extension_obstruction_of_regular_trace

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qHolomorphicExtensionObstruction
