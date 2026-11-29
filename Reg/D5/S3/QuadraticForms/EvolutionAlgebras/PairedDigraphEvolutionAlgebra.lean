import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-bound audit of the product range spanning the paired coordinate space. -/

set_option autoImplicit false
-- The packed parameter type combines the two independently quantified source universes.
set_option linter.checkUnivs false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra

/-- The parameters of the product observation, in the original binder order. -/
abbrev Inputs.{u,v} :=
  Σ _ : ℕ, Σ K : Type u, Σ _ : Field K, Σ V : Type v, Σ _ : Fintype V,
    Σ R : V → V → Prop, DecidableRel R

abbrev states.{u,v} (p : Inputs.{u,v}) := Fin p.1 → Coordinates p.2.1 p.2.2.2.1
abbrev outputs.{u,v} (p : Inputs.{u,v}) := Coordinates p.2.1 p.2.2.2.1

abbrev signature.{u,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{u,v} states outputs

noncomputable def actual.{u,v} : Realization signature.{u,v} :=
  realize signature.{u,v}
    (fun _ ⟨m, K, field, V, finite, R, dec⟩ x => @graphProduct K field V finite R dec m x)
    (fun e => nomatch e)

def rejected.{u,v} : Realization signature.{u,v} :=
  realize signature.{u,v}
    (fun _ ⟨_, _, field, _, _, _, _⟩ _ =>
      letI := field
      0)
    (fun e => nomatch e)

abbrev arena.{u,v} : Arena where
  signature := signature.{u,v}
  Law S := ∀ {m : ℕ} {K : Type u} [field : Field K] {V : Type v}
      [finite : Fintype V] (R : V → V → Prop) [dec : DecidableRel R], 0 < m →
    Submodule.span K (Set.range (S.readout () ⟨m, K, field, V, finite, R, dec⟩)) = ⊤

private abbrev ExampleField.{u} := ULift.{u} ℚ
private abbrev ExampleVertex.{v} := ULift.{v} Unit
private abbrev exampleRelation.{v} (_ _ : ExampleVertex.{v}) := False

private theorem rejected_law.{u,v} : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro h
  let K := ExampleField.{u}
  let V := ExampleVertex.{v}
  have hspan : Submodule.span K (Set.range
      (fun _ : Fin 1 → Coordinates K V => (0 : Coordinates K V))) = ⊤ :=
    h (m := 1) (K := K) exampleRelation (by decide)
  have hbot : Submodule.span K (Set.range
      (fun _ : Fin 1 → Coordinates K V => (0 : Coordinates K V))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, rfl⟩
    exact Submodule.zero_mem _
  exact (not_le_of_gt (bot_lt_top : (⊥ : Submodule K (Coordinates K V)) < ⊤)) (hspan ▸ hbot)

noncomputable def source_registration.{u,v} :
    Registration arena.{u,v} (type_of% @perfect.{u,v}) where
  actual := actual.{u,v}
  bridge := Iff.rfl
  variation := ⟨perfect, rejected.{u,v}, rejected_law.{u,v}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual.{u,v} rejected.{u,v} rejected_law.{u,v}
  dependence := by
    intro i
    let K := ExampleField.{u}
    let V := ExampleVertex.{v}
    let v₀ : V := ⟨()⟩
    let r := exampleRelation.{v}
    refine ⟨⟨1, K, inferInstance, V, inferInstance, r, inferInstance⟩,
      fun _ => naturalBasis (.inr v₀), fun _ => 0, ?_⟩
    change graphProduct r 1 (fun _ => naturalBasis (K := K) (.inr v₀)) ≠
      graphProduct r 1 (fun _ => 0)
    rw [graphProduct_f r (by decide : 0 < 1)]
    have hz : graphProduct r 1 (fun _ => (0 : Coordinates K V)) = 0 := by
      apply (graphProduct r 1).map_coord_zero (i := (0 : Fin 1))
      rfl
    rw [hz]
    exact (naturalBasis (K := K) (V := V)).linearIndependent.ne_zero _

noncomputable def registration.{u,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@perfect.{u,v}) (Realization signature.{u,v}) Type Unit where
  unitName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra.perfect.unit
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v}
    (fun _ ⟨m, K, field, V, finite, R, dec⟩ x => @graphProduct K field V finite R dec m x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
    definition := none
    coordinates := #[0, 1, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
