import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.FiniteGeometry.SphericalSimplexPolar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source audit for the polar set of the spherical simplex. -/

open scoped InnerProductSpace

noncomputable section
namespace Reg.D5.S3.Geometry.FiniteGeometry.SphericalSimplexPolar

open _root_.SphericalSimplexPolar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

abbrev Parameters :=
  Σ I : Type u, Σ E : Type v, Σ _ : NormedAddCommGroup E, InnerProductSpace ℝ E

namespace Parameters
abbrev I (p : Parameters.{u,v}) : Type u := p.1
abbrev E (p : Parameters.{u,v}) : Type v := p.2.1
abbrev normed (p : Parameters.{u,v}) : NormedAddCommGroup p.E := p.2.2.1
attribute [instance] normed
abbrev inner (p : Parameters.{u,v}) : InnerProductSpace ℝ p.E := p.2.2.2
attribute [instance] inner
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u,v}
  State p := Set p.E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.E
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ S => polar S) (fun e => nomatch e)

def erased : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law r := ∀ {I : Type u} {E : Type v} [Finite I] [nrm : NormedAddCommGroup E]
    [ip : InnerProductSpace ℝ E]
    (b : Module.Basis I ℝ E) (n : I → E)
    (hb : ∀ i, ‖b i‖ = 1) (hn : ∀ i, ‖n i‖ = 1)
    (hz : ∀ i j, j ≠ i → ⟪n i, b j⟫_ℝ = 0)
    (hp : ∀ i, 0 < ⟪n i, b i⟫_ℝ),
    r.readout () ⟨I, E, nrm, ip⟩ (simplex n) = simplex n ↔
      (∀ i, n i = b i) ∧ Orthonormal ℝ b

private theorem bridge : (type_of% (@self_polar_iff.{u,v})) ↔ arena.{u,v}.Law actual :=
  Iff.rfl

private abbrev sampleI := ULift.{u} Unit
private abbrev sampleCoordinate := ULift.{v} Unit
private abbrev sampleE := EuclideanSpace ℝ sampleCoordinate.{v}

private abbrev sample : Parameters.{u,v} :=
  ⟨sampleI, sampleE, inferInstance, inferInstance⟩

private def sampleBasis : Module.Basis sampleI.{u} ℝ sampleE.{v} :=
  (EuclideanSpace.basisFun sampleCoordinate.{v} ℝ).toBasis.reindex
    (Equiv.ofUnique _ _)

private theorem sampleON : Orthonormal ℝ (sampleBasis.{u,v} : sampleI.{u} → sampleE.{v}) := by
  refine ⟨fun i => ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  unfold sampleBasis
  rw [Module.Basis.reindex_apply]
  exact (EuclideanSpace.basisFun sampleCoordinate.{v} ℝ).orthonormal.norm_eq_one _

private theorem sample_diag (i : sampleI.{u}) :
    ⟪sampleBasis.{u,v} i, sampleBasis i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, sampleON.norm_eq_one, one_pow]

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  let b := sampleBasis.{u,v}
  have equality := (@h sampleI sampleE _ _ _ b b
    sampleON.norm_eq_one sampleON.norm_eq_one
      (fun i j ne => (ne (Subsingleton.elim j i)).elim)
      (fun i => by rw [sample_diag]; exact zero_lt_one)).2 ⟨fun _ => rfl, sampleON⟩
  change (∅ : Set sampleE.{v}) = simplex (b : sampleI.{u} → sampleE.{v}) at equality
  have member : b default ∈ simplex (b : sampleI.{u} → sampleE.{v}) := by
    refine ⟨sampleON.norm_eq_one _, fun i => ?_⟩
    rw [Subsingleton.elim i default, sample_diag]
    exact zero_le_one
  have impossible : b default ∈ (∅ : Set sampleE.{v}) := equality.symm ▸ member
  exact impossible

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro role
  cases role
  let x : sampleE.{v} := sampleBasis.{u,v} default
  refine ⟨sample, ∅, {-x}, ?_⟩
  change polar (∅ : Set sampleE.{v}) ≠ polar ({-x} : Set sampleE.{v})
  intro eq
  have member : x ∈ polar (∅ : Set sampleE.{v}) := by
    refine ⟨sampleON.norm_eq_one _, PointedCone.mem_dual.mpr ?_⟩
    intro y hy
    exact hy.elim
  have member' : x ∈ polar ({-x} : Set sampleE.{v}) := eq ▸ member
  have hp := PointedCone.mem_dual.mp member'.2 (Set.mem_singleton (-x))
  change 0 ≤ ⟪-x, x⟫_ℝ at hp
  rw [inner_neg_left, show ⟪x, x⟫_ℝ = 1 from sample_diag default] at hp
  exact (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) hp

def family : Registration arena.{u,v} (type_of% (@self_polar_iff.{u,v})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@self_polar_iff.{u,v}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@self_polar_iff.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `SphericalSimplexPolar.self_polar_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.SphericalSimplexPolar.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => polar S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SphericalSimplexPolar
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.FiniteGeometry.SphericalSimplexPolar
