import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.ULift
import Mathlib.RingTheory.Finiteness.Basic

/-! The complete lower-bound source telescope is preserved in `arena.Law`.
The parameter domain contains the original vector-space carrier and the original
finite probe set. Its hypotheses and dictionaries remain fixed source binders,
not freely varied observation coordinates. This source declaration still needs
compiled binding evidence; its presence alone does not certify registration. -/

noncomputable section

namespace Reg.D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling

open LeanInformationAudit
open _root_.D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
open _root_.D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling
open _root_.D5.S3.ConceptDynamics.InformationEscape

universe u

structure Inputs where
  H : Type u
  probes : Finset H

abbrev signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature.{u}
    (fun (_ : Unit) (p : Inputs.{u}) (n : ℕ) => decide (n ≤ p.probes.card))
    (fun a => nomatch a)

def erased : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature.{u} (fun _ _ _ => false) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature.{u}
  Law r := ∀ {H : Type u} [AddCommGroup H] [Module F₂ H] [FiniteDimensional F₂ H]
    (b : LinearMap.BilinForm F₂ H) (_hs : b.IsSymm) (_hnd : b.Nondegenerate)
    (s : Finset H) {a₀ : H} (_ha₀ : a₀ ∈ s)
    (_hW : ∀ t ∈ probeKernel b (s : Set H) a₀, b t t = 0 → t = 0),
      r.readout () { H := H, probes := s } (Module.finrank F₂ H) = true

abbrev sourceScope := type_of% (@sampling_card_lower.{u})

theorem bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h H groupInst moduleInst finiteDimInst b hs hnd s a₀ ha₀ hW
    change decide (Module.finrank F₂ H ≤ s.card) = true
    exact decide_eq_true (h b hs hnd s ha₀ hW)
  · intro h H groupInst moduleInst finiteDimInst b hs hnd s a₀ ha₀ hW
    have ht := h b hs hnd s ha₀ hW
    change decide (Module.finrank F₂ H ≤ s.card) = true at ht
    exact of_decide_eq_true ht

private abbrev Point : Type u := ULift.{u, 0} PUnit.{1}

private def point : Inputs.{u} where
  H := Point.{u}
  probes := {0}

private theorem point_nondegenerate :
    (0 : LinearMap.BilinForm F₂ Point.{u}).Nondegenerate := by
  constructor <;> intro x _ <;> exact Subsingleton.elim x 0

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have impossible := h (H := Point.{u}) (0 : LinearMap.BilinForm F₂ Point.{u})
    LinearMap.BilinForm.isSymm_zero point_nondegenerate.{u} {0} (a₀ := 0)
    (Finset.mem_singleton_self 0) (by intro t _ _; exact Subsingleton.elim t 0)
  change false = true at impossible
  cases impossible

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual.{u}
  bridge := bridge.{u}
  variation := ⟨bridge.{u}.mp (@sampling_card_lower.{u}), erased.{u}, erased_fails.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased.{u}, ?_, rfl, erased_fails.{u}⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    let p : Inputs.{u} := point.{u}
    let bound : ℕ := p.probes.card
    refine ⟨p, (0 : ℕ), (bound + 1 : ℕ), ?_⟩
    change decide ((0 : ℕ) ≤ bound) ≠ decide (bound + 1 ≤ bound)
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@sampling_card_lower.{u})
      (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling.sampling_card_lower.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature.{u}
    (fun (_ : Unit) (p : Inputs.{u}) (n : ℕ) => decide (n ≤ p.probes.card))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling
