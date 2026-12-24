import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour

/-! The aggregate emerald degree observed on the retained incidence set. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
open scoped BigOperators

universe u v w

noncomputable section

abbrev Params :=
  Σ I : Type u, Σ V : Type v, Σ E : Type w, Σ _ : Ribbon I V E, Fintype E

abbrev signature : Signature where
  Params := Params.{u,v,w}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ p T => by
    letI := p.2.2.2.2
    exact ∑ g, p.2.2.2.1.emeraldDegree T g) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law X := ∀ {I : Type u} {V : Type v} {E : Type w}
    (R : Ribbon I V E) [f : Fintype E] (T : Finset I),
    X.readout () ⟨I, V, E, R, f⟩ T = T.card

private def singleRibbon : Ribbon (ULift.{u} Unit) (ULift.{v} Unit) (ULift.{w} Unit) where
  violet := fun _ => ⟨()⟩
  emerald := fun _ => ⟨()⟩
  rotation := Equiv.refl _
  tail_rotation := fun _ => rfl
  cyclic_star := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij : i = j := Subsingleton.elim i j
    subst j
    cases b <;> cases c
    · exact Equiv.Perm.SameCycle.refl _ _
    · simp at h
    · simp at h
    · exact Equiv.Perm.SameCycle.refl _ _

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  have bad := h singleRibbon.{u,v,w} {⟨()⟩}
  change 0 = (1 : ℕ) at bad
  exact Nat.zero_ne_one bad

def family : Registration arena.{u,v,w} (type_of% (@Ribbon.sum_emeraldDegree.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Ribbon.sum_emeraldDegree.{u,v,w}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, ULift.{v} Unit, ULift.{w} Unit,
      singleRibbon.{u,v,w}, inferInstance⟩, ∅, {⟨()⟩}, ?_⟩
    change (∑ g, singleRibbon.{u,v,w}.emeraldDegree ∅ g) ≠
      (∑ g, singleRibbon.{u,v,w}.emeraldDegree {⟨()⟩} g)
    rw [Ribbon.sum_emeraldDegree, Ribbon.sum_emeraldDegree]
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Ribbon.sum_emeraldDegree.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName := Lean.Name.str ``Ribbon.sum_emeraldDegree "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
