import D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits

open _root_.D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev Position := ULift.{u} Bool
private abbrev Label := ULift.{v} Bool

private def color (p : Position.{u}) : Label.{v} := ⟨p.down⟩

private theorem model_rows : (rows color.{u,v} Set.univ).card = 2 := by
  classical
  simp [rows]

private theorem model_weight (y : Label.{v}) : weight color.{u,v} y = 1 := by
  classical
  have e : rows color.{u,v} ({y} : Set Label.{v}) = {⟨y.down⟩} := by
    ext p
    simp [rows, color, ← ULift.down_inj]
  rw [weight, e]
  simp

private theorem model_colors : colors color.{u,v} Set.univ = Finset.univ := by
  classical
  ext y
  simp only [colors, Set.mem_univ, Finset.filter_true, Finset.mem_univ,
    Finset.mem_image, true_and, iff_true]
  exact ⟨⟨y.down⟩, rfl⟩

private theorem model_has_color : (colors color.{u,v} Set.univ).Nonempty := by
  rw [model_colors]
  exact Finset.univ_nonempty

private theorem model_max : maximum color.{u,v} Set.univ = 1 := by
  classical
  unfold maximum
  rw [model_colors]
  have hw : weight color.{u,v} = fun _ => 1 := funext model_weight
  rw [hw, Finset.sup_const Finset.univ_nonempty]

private theorem model_modes : modes color.{u,v} Set.univ = Finset.univ := by
  classical
  simp [modes, model_colors, model_weight, model_max]

private theorem model_separates {M : Type w} {h : Label.{v} → M} (hi : Function.Injective h) :
    ¬ CommonMode color.{u,v} Set.univ Set.univ h := by
  rintro ⟨b, hb⟩
  have h₀ := (hb (⟨false⟩ : Label.{v}) (by rw [model_modes]; exact Finset.mem_univ _)).2
  have h₁ := (hb (⟨true⟩ : Label.{v}) (by rw [model_modes]; exact Finset.mem_univ _)).2
  have eq : (⟨false⟩ : Label.{v}) = ⟨true⟩ := hi (h₀.trans h₁.symm)
  cases eq

private theorem model_optimal {M : Type w} {h : Label.{v} → M} (hi : Function.Injective h) :
    Optimal color.{u,v} Set.univ Set.univ h 2 := by
  classical
  have hh := summary_optimum (f := color.{u,v}) (A := Set.univ) (B := Set.univ) h inferInstance
  simpa [model_rows, model_max, model_separates hi] using hh

private theorem model_hit (y : Label.{v}) :
    hits color.{u,v} Set.univ Set.univ (fun _ => ()) (fun _ => y) = 1 := by
  classical
  rw [hits_constant]
  simp [colorScore, model_rows, model_weight]

private abbrev setSig := signature (Type v) Set Set
private def setActual : Realization setSig.{v} :=
  realize setSig (fun _ _ A => A) (fun e => nomatch e)
private def setErased : Realization setSig.{v} :=
  realize setSig (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem setDependence (r : Unit) :
    ∃ (P : Type v) (a b : Set P), setActual.readout r P a ≠ setActual.readout r P b := by
  refine ⟨Label.{v}, ∅, Set.univ, ?_⟩
  intro h
  have ht : (⟨false⟩ : Label.{v}) ∈ (Set.univ : Set Label.{v}) := trivial
  change (∅ : Set Label.{v}) = Set.univ at h
  rw [← h] at ht
  exact ht

private abbrev natSig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def natActual : Realization natSig := realize natSig (fun _ _ n => n) (fun e => nomatch e)
private def natErased : Realization natSig := realize natSig (fun _ _ _ => 0) (fun e => nomatch e)

namespace Fixed

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := setSig.{v}
  Law R :=
    ∀ {X : Type u} {Y : Type v} [Fintype X] {f : X → Y} {A B : Set Y} (y : Y),
      hits f A B (fun _ => ()) (fun _ => y) = colorScore f (R.readout () Y A) B y

private theorem bad : ¬ arena.{u,v}.Law setErased := by
  intro H
  classical
  let y : Label.{v} := ⟨false⟩
  have e := H (f := color.{u,v}) (A := Set.univ) (B := Set.univ) y
  change hits color Set.univ Set.univ (fun _ => ()) (fun _ => y) =
    colorScore color.{u,v} ∅ Set.univ y at e
  rw [model_hit] at e
  simp [colorScore, rows, model_weight] at e

def source : Registration arena.{u,v} (type_of% @hits_constant.{u,v}) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@hits_constant.{u,v}, setErased, bad⟩
  sensitivity := sensitivity arena.Law setActual setErased bad
  dependence := setDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hits_constant.{u,v}) (Realization setSig.{v}) Unit Unit where
  unitName := .str ``hits_constant "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSig (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fixed

namespace Summary

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := setSig.{v}
  Law R :=
    ∀ {X : Type u} {Y : Type v} {M : Type w} [Fintype X] {f : X → Y} {A B : Set Y}
      (h : Y → M) (_ : Nonempty (M → Y)),
      Optimal f A B h (by
        classical
        exact (rows f (R.readout () Y A)).card * maximum f B -
          if CommonMode f A B h then maximum f B else 0)

private theorem bad : ¬ arena.{u,v,w}.Law setErased := by
  intro H
  classical
  let h : Label.{v} → ULift.{w} Bool := fun y => ⟨y.down⟩
  have hinj : Function.Injective h := fun _ _ e => ULift.ext (congrArg (fun z : ULift.{w} Bool => z.down) e)
  have hbad := H (f := color.{u,v}) (A := Set.univ) (B := Set.univ) h inferInstance
  have hzero : Optimal color.{u,v} Set.univ Set.univ h 0 := by
    change Optimal color.{u,v} Set.univ Set.univ h
      ((rows color.{u,v} ∅).card * maximum color Set.univ -
        if CommonMode color Set.univ Set.univ h then maximum color Set.univ else 0) at hbad
    simpa [rows] using hbad
  obtain ⟨decode, hd⟩ := (model_optimal hinj).2
  have := hzero.1 decode
  omega

def source : Registration arena.{u,v,w} (type_of% @summary_optimum.{u,v,w}) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@summary_optimum.{u,v,w}, setErased, bad⟩
  sensitivity := sensitivity arena.Law setActual setErased bad
  dependence := setDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@summary_optimum.{u,v,w}) (Realization setSig.{v}) Unit Unit where
  unitName := .str ``summary_optimum "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSig (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Summary

namespace Loss

private abbrev arena : Arena where
  signature := natSig
  Law R :=
    ∀ {X : Type u} {Y : Type v} {M : Type w} [Fintype X] {f : X → Y} {A B : Set Y}
      (_ : (colors f B).Nonempty) (h : Y → M) (full reduced : ℕ)
      (_ : Optimal f A B id full) (_ : Optimal f A B h reduced),
      (full = reduced + maximum f B ↔
        (modes f B).Nontrivial ∧ CommonMode f A B h) ∧
      (R.readout () () full = reduced ↔
        ¬ ((modes f B).Nontrivial ∧ CommonMode f A B h))

private theorem bad : ¬ arena.{u,v,w}.Law natErased := by
  intro H
  classical
  let h : Label.{v} → ULift.{w} Bool := fun y => ⟨y.down⟩
  have hinj : Function.Injective h := fun _ _ e => ULift.ext (congrArg (fun z : ULift.{w} Bool => z.down) e)
  have hf : Optimal color.{u,v} Set.univ Set.univ id 2 := model_optimal (fun _ _ e => e)
  have e := H model_has_color.{u,v} h 2 2 hf (model_optimal hinj)
  have e0 := e.2.mpr (fun modesTogether => model_separates hinj modesTogether.2)
  change 0 = 2 at e0
  exact (by decide : (0 : ℕ) ≠ 2) e0

def source : Registration arena.{u,v,w} (type_of% @hit_loss.{u,v,w}) where
  actual := natActual
  bridge := Iff.rfl
  variation := ⟨@hit_loss.{u,v,w}, natErased, bad⟩
  sensitivity := sensitivity arena.Law natActual natErased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hit_loss.{u,v,w}) (Realization natSig) Unit Unit where
  unitName := .str ``hit_loss "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natSig (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Loss

end

end Reg.D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
