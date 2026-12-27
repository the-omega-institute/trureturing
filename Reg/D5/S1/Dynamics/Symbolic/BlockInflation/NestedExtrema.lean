import D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the quantifiers outside the first block. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema

universe u v

namespace Blocks

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun ι => List (Quantifier ι)) (fun ι => List (Quantifier ι))

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ _ qs => outsideFirstBlock qs)
    (fun e => nomatch e)

/-- The later blocks are forgotten. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} [DecidableEq ι] {A : Type v} [Lattice A] [Nontrivial A] {b : ℕ} (_ :
      2 ≤ b)
    (qs : List (Quantifier ι)) (_ : (qs.map Quantifier.axis).Nodup),
    ScaleLaw (nestedRule qs : ((ι → ℤ) → A) → (ι → ℤ) → A) b ↔
      ∀ q ∈ T.readout () ι qs, q.hi = q.lo + 1

/-- The minimum over three cells of the second axis. -/
private def inner : Quantifier (ULift.{u} Bool) := ⟨⟨true⟩, false, 0, 2, zero_le_two⟩

/-- A maximum over two cells of the first axis, followed by `inner`. -/
private def pair : List (Quantifier (ULift.{u} Bool)) := [⟨⟨false⟩, true, 0, 1, zero_le_one⟩, inner]

private theorem outsideFirstBlock_pair : outsideFirstBlock pair.{u} = [inner] := by
  simp [outsideFirstBlock, pair, inner]

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have hnd : (pair.{u}.map Quantifier.axis).Nodup := by simp [pair, inner]
  have h := (scaleLaw_nestedRule_iff (A := Set PUnit.{v + 1}) le_rfl pair hnd).1
    ((law le_rfl pair hnd).2 fun q hq => absurd hq List.not_mem_nil) inner
    (by rw [outsideFirstBlock_pair]; exact List.mem_singleton_self _)
  exact absurd h (by norm_num [inner])

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨ULift Bool, ([] : List (Quantifier (ULift Bool))), pair, fun h => ?_⟩
  have h1 : outsideFirstBlock [] = outsideFirstBlock pair.{u} := h
  rw [outsideFirstBlock_pair] at h1
  exact absurd h1 (by simp [outsideFirstBlock])

noncomputable def source : Registration arena.{u,v} (type_of% @scaleLaw_nestedRule_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_nestedRule_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_nestedRule_iff.{u,v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_nestedRule_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ qs => outsideFirstBlock qs)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "domain", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Blocks

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
