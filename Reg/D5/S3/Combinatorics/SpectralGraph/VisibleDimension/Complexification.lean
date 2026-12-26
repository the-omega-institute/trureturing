import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the complexification of a real subrepresentation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
open private isIrreducible_iff_isAtom from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

universe u v

namespace IsIrreducibleIffComplexify

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type u, Σ _ : Group G, Σ Y : Type v, Σ _ : MulAction G Y, Fintype Y)
    (fun p => letI := p.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2
      Subrepresentation (permRep p.1 p.2.2.1)) (fun p => letI := p.2.1; letI := p.2.2.2.1;
      Subrepresentation (permRepC p.1 p.2.2.1))

private noncomputable def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, _⟩ W => complexify W) (fun e => nomatch e)

/-- Every complexification is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, _⟩ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {G : Type u} [gG : Group G] {Y : Type v} [aY : MulAction G Y] [fY : Fintype Y]
    {W : Subrepresentation (permRep G Y)},
    IsRealType (complexify W).toRepresentation ∧
    (W.toRepresentation.IsIrreducible ↔
      (R.readout () ⟨G, gG, Y, aY, fY⟩ W).toRepresentation.IsIrreducible ∨
      ∃ T : Subrepresentation (permRepC G Y), T.toRepresentation.IsIrreducible ∧
        ¬ IsRealType T.toRepresentation ∧ Disjoint T (conjRep T) ∧
        T ⊔ conjRep T = complexify W)

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h0 : finrank ℝ (EuclideanSpace ℝ PUnit.{v + 1}) = 1 := by simp
  have h1 : finrank ℂ (PUnit.{v + 1} → ℂ) = 1 := by simp
  rcases (law (G := PUnit.{u + 1}) (Y := PUnit.{v + 1}) (W := ⊤)).2.1 (top_irreducible _ h0) with
    h | ⟨T, hT, -, hd, -⟩
  · exact ((isIrreducible_iff_isAtom _).1 h).1 rfl
  · obtain rfl := (eq_bot_or_eq_top_of_line h1 T).resolve_left ((isIrreducible_iff_isAtom _).1 hT).1
    have h2 := (Submodule.disjoint_def.1 (show Disjoint (⊤ : Submodule ℂ (PUnit.{v + 1} → ℂ))
      (conjRep (⊤ : Subrepresentation (permRepC PUnit.{u + 1} PUnit.{v + 1}))).toSubmodule from
        disjoint_iff.2 (congrArg Subrepresentation.toSubmodule hd.eq_bot)))
      (fun _ => 1) Submodule.mem_top Submodule.mem_top
    exact one_ne_zero (congrFun h2 PUnit.unit)

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, PUnit.{v + 1}, inferInstance, inferInstance⟩,
    (⊤ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1})),
    (⊥ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1})), fun h => ?_⟩
  have h1 : (fun _ => 1 : PUnit.{v + 1} → ℂ) ∈
      (complexify (⊤ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1}))).toSubmodule :=
    ⟨Submodule.mem_top, Submodule.mem_top⟩
  have h0 : complexify (⊤ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1})) =
      complexify (⊥ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1})) := h
  have h2 : (fun _ => 1 : PUnit.{v + 1} → ℂ) ∈
      (complexify (⊥ : Subrepresentation (permRep PUnit.{u + 1} PUnit.{v + 1}))).toSubmodule := by
    rw [← h0]
    exact h1
  have h3 : reMap (fun _ => 1 : PUnit.{v + 1} → ℂ) = 0 := h2.1
  have h4 := congrArg (fun f : EuclideanSpace ℝ PUnit.{v + 1} => f PUnit.unit) h3
  exact one_ne_zero (α := ℝ) h4

noncomputable def source :
    Registration arena.{u, v} (type_of% @isIrreducible_iff_complexify.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isIrreducible_iff_complexify.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isIrreducible_iff_complexify.{u, v})
    (Realization signature.{u, v}) Unit Unit where
  unitName := .str ``isIrreducible_iff_complexify "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, _, _, _⟩ W => complexify W) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg",
        "fn", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsIrreducibleIffComplexify

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
