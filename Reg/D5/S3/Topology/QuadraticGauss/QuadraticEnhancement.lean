import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Finiteness.Basic

/-!
The observation is the actual complex response function on enhancements and
marked backgrounds. The source laws retain their complete original telescopes.
Only roles are finite; binary modules, pairings, probe sets and enhancement
families retain their actual dependent types. No Boolean encoding of an entire
source proposition is used.

These are registration attempts, not claims of a successful runtime binding.
-/

noncomputable section

namespace Reg.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement

open LeanInformationAudit
open _root_.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
open _root_.D5.S3.ConceptDynamics.InformationEscape

universe u

structure Inputs where
  H : Type u
  [group : AddCommGroup H]
  [moduleInst : Module F₂ H]
  [finite : Fintype H]
  pairing : LinearMap.BilinForm F₂ H

attribute [instance] Inputs.group Inputs.moduleInst Inputs.finite

abbrev signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State p := Enhancement p.pairing
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.H → ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def absoluteActual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ (p : Inputs) (q : Enhancement p.pairing) => q.gaussResponse)
    (fun e => nomatch e)

def normalizedActual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ (p : Inputs) (q : Enhancement p.pairing) => q.normalizedGaussResponse)
    (fun e => nomatch e)

def erased : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem single_sensitivity
    (law : DependentFamily.Realization signature.{u} → Prop)
    (actual bad : DependentFamily.Realization signature.{u}) (hbad : ¬ law bad) :
    DependentFamily.Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hbad⟩
    · intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private abbrev Line := ULift.{u} F₂

private def linePairing : LinearMap.BilinForm F₂ Line.{u} :=
  LinearMap.BilinForm.congr
    (ULift.moduleEquiv : Line.{u} ≃ₗ[F₂] F₂).symm (LinearMap.mul F₂ F₂)

private theorem lineSymmetric : linePairing.{u}.IsSymm := by
  constructor
  intro x y
  change x.down * y.down = y.down * x.down
  exact mul_comm _ _

private theorem lineNondegenerate : linePairing.{u}.Nondegenerate := by
  constructor
  · intro x hx
    apply ULift.ext
    have h := hx (ULift.up 1)
    change x.down * 1 = 0 at h
    simpa using h
  · intro x hx
    apply ULift.ext
    have h := hx (ULift.up 1)
    change 1 * x.down = 0 at h
    simpa using h

private def lineEnhancement : Enhancement linePairing.{u} where
  value x := if x.down = 0 then 0 else 1
  quadratic x y := by
    change (if x.down + y.down = 0 then (0 : Z₄) else 1) =
      (if x.down = 0 then 0 else 1) + (if y.down = 0 then 0 else 1) +
        double (x.down * y.down)
    have table : ∀ x y : F₂,
        (if x + y = 0 then (0 : Z₄) else 1) =
          (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) + double (x * y) := by
      decide
    exact table x.down y.down

private def linePoint : Inputs.{u} where
  H := Line
  pairing := linePairing

private theorem lineOne_ne_zero : (ULift.up 1 : Line.{u}) ≠ 0 := by
  intro h
  exact (by decide : (1 : F₂) ≠ 0) (congrArg ULift.down h)

private theorem lineTwist_ne :
    lineEnhancement.{u}.twist (ULift.up 1) ≠ lineEnhancement := by
  intro h
  have ht := lineEnhancement.twist_injective lineNondegenerate
    (h.trans lineEnhancement.twist_zero.symm)
  exact lineOne_ne_zero ht

private theorem absolute_dependence :
    DependentFamily.ObservationalDependence signature.{u} absoluteActual := by
  intro _
  refine ⟨linePoint, lineEnhancement.twist (ULift.up 1), lineEnhancement, ?_⟩
  change (lineEnhancement.twist (ULift.up 1)).gaussResponse ≠ lineEnhancement.gaussResponse
  intro h
  have he := (lineEnhancement.absolute_twist_iff lineSymmetric lineNondegenerate
    (ULift.up 1) {0}).mp (fun a _ => congrFun h a) 0 (Set.mem_singleton 0)
  change (1 : Z₄) + double 0 = 0 at he
  exact (by decide : (1 : ZMod 4) ≠ 0)
    (by simpa only [map_zero, add_zero] using he)

private theorem normalized_dependence :
    DependentFamily.ObservationalDependence signature.{u} normalizedActual := by
  intro _
  refine ⟨linePoint, lineEnhancement.twist (ULift.up 1), lineEnhancement, ?_⟩
  change (lineEnhancement.twist (ULift.up 1)).normalizedGaussResponse ≠
    lineEnhancement.normalizedGaussResponse
  intro h
  have he := (lineEnhancement.normalized_twist_iff lineSymmetric lineNondegenerate
    (ULift.up 1) {ULift.up 1}).mp (fun a _ => congrFun h a)
  have hz := (LinearMap.BilinForm.mem_orthogonal_iff.mp he) (ULift.up 1)
    (Submodule.subset_span (Set.mem_singleton (ULift.up 1)))
  change (1 : F₂) * 1 = 0 at hz
  norm_num at hz

namespace NormalizedInjectivity

abbrev arena : DependentFamily.Arena where
  signature := signature.{u}
  Law r := ∀ {H : Type u} [AddCommGroup H] [Module F₂ H]
    {b : LinearMap.BilinForm F₂ H} [Fintype H] [FiniteDimensional F₂ H]
    (_q₀ : Enhancement b) (_hs : b.IsSymm) (_hnd : b.Nondegenerate) (P : Set H),
      Function.Injective (fun q : Enhancement b => fun a : P =>
        r.readout () { H := H, pairing := b } q a) ↔ Submodule.span F₂ P = ⊤

abbrev sourceScope := type_of% (@Enhancement.normalized_injective_iff.{u})

theorem bridge : sourceScope.{u} ↔ arena.{u}.Law normalizedActual := by
  constructor
  · intro h H group moduleInst b finite dimension q₀ hs hnd P
    simpa [normalizedActual, DependentFamily.realize] using h q₀ hs hnd P
  · intro h H group moduleInst b finite dimension q₀ hs hnd P
    simpa [normalizedActual, DependentFamily.realize] using h q₀ hs hnd P

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hi := (h lineEnhancement lineSymmetric lineNondegenerate Set.univ).mpr
    (by simp)
  exact lineTwist_ne (hi (by rfl))

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := normalizedActual
  bridge := bridge
  variation := ⟨bridge.mp (@Enhancement.normalized_injective_iff.{u}), erased, erased_fails⟩
  sensitivity := single_sensitivity arena.Law normalizedActual erased erased_fails
  dependence := normalized_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Enhancement.normalized_injective_iff.{u})
    (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.QuadraticEnhancement.Enhancement.normalized_injective_iff.audit
  realizationName :=
    `Reg.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement.NormalizedInjectivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ (p : Inputs) (q : Enhancement p.pairing) => q.normalizedGaussResponse)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedInjectivity

namespace AbsoluteInjectivity

abbrev arena : DependentFamily.Arena where
  signature := signature.{u}
  Law r := ∀ {H : Type u} [AddCommGroup H] [Module F₂ H]
    {b : LinearMap.BilinForm F₂ H} [Fintype H] [FiniteDimensional F₂ H]
    (_q₀ : Enhancement b) (_hs : b.IsSymm) (_hnd : b.Nondegenerate)
    (P : Set H) {a₀ : H} (_ha₀ : a₀ ∈ P),
      Function.Injective (fun q : Enhancement b => fun a : P =>
        r.readout () { H := H, pairing := b } q a) ↔
          ∀ t ∈ probeKernel b P a₀, b t t = 0 → t = 0

abbrev sourceScope := type_of% (@Enhancement.absolute_injective_iff.{u})

theorem bridge : sourceScope.{u} ↔ arena.{u}.Law absoluteActual := by
  constructor
  · intro h H group moduleInst b finite dimension q₀ hs hnd P a₀ ha₀
    simpa [absoluteActual, DependentFamily.realize] using h q₀ hs hnd P ha₀
  · intro h H group moduleInst b finite dimension q₀ hs hnd P a₀ ha₀
    simpa [absoluteActual, DependentFamily.realize] using h q₀ hs hnd P ha₀

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hi := (h lineEnhancement lineSymmetric lineNondegenerate Set.univ
    (a₀ := 0) (Set.mem_univ 0)).mpr (by
      intro t _ ht
      apply ULift.ext
      change t.down * t.down = 0 at ht
      exact mul_self_eq_zero.mp ht)
  exact lineTwist_ne (hi (by rfl))

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := absoluteActual
  bridge := bridge
  variation := ⟨bridge.mp (@Enhancement.absolute_injective_iff.{u}), erased, erased_fails⟩
  sensitivity := single_sensitivity arena.Law absoluteActual erased erased_fails
  dependence := absolute_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Enhancement.absolute_injective_iff.{u})
    (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.QuadraticEnhancement.Enhancement.absolute_injective_iff.audit
  realizationName :=
    `Reg.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement.AbsoluteInjectivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ (p : Inputs) (q : Enhancement p.pairing) => q.gaussResponse)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AbsoluteInjectivity

/-! `absolute_fiber_iff` has two separate response-function occurrences. Its
faithful replacement needs two independently sensitive roles, including the
unchanged-response anchor, rather than assigning one role to both occurrences.
No registration is asserted for that target here. The remaining public helper
targets likewise have no completed source selection in this file.
-/

end Reg.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
