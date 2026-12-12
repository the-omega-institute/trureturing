import D5.S3.Quantum.Analysis.TraceClass.LocalizedCrossGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! # Registration for the localized mixed Gram tail estimate -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit TraceClass HilbertSchmidt
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedCrossGram

universe u v

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x _ => x ≤ -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type v} [Countable ι] {w : Set H}
    (b : HilbertBasis w ℂ H) (R S : H →L[ℂ] H) (Q : ι → H →L[ℂ] H)
    (_hQ : ∀ j, IsStarProjection (Q j)) (_hresolution : ∀ x : H, HasSum (fun j => Q j x) x)
    (_hR : ∀ j, IsHilbertSchmidt (Q j * R)) (_hS : ∀ j, IsHilbertSchmidt (Q j * S))
    (_hlocal : Summable (fun j => localizedCrossGramBound b R S (Q j))),
    ∃ L : ι → TraceClass H, (∀ j, (L j).1 = star (Q j * R) * (Q j * S)) ∧
      ∃ hT : IsTraceClass (star R * S),
        HasSum L (ofOperator (star R * S) hT) ∧
        ∀ F : Finset ι, A.readout () ()
          ‖ofOperator (star R * S) hT - ∑ j ∈ F, L j‖
          (∑' j : {j // j ∉ F}, localizedCrossGramBound b R S (Q j.1))

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro law
  let H := EuclideanSpace ℂ (ULift.{u} Unit)
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let Q : ULift.{v} Unit → H →L[ℂ] H := fun _ => 1
  have hQ (j : ULift.{v} Unit) : IsStarProjection (Q j) := IsStarProjection.one _
  have hresolution (x : H) : HasSum (fun j => Q j x) x := by
    simp [Q]
  have hlocalHS (j : ULift.{v} Unit) : IsHilbertSchmidt (Q j * 0) := by
    simpa only [mul_zero] using (isHilbertSchmidt_zero (H := H))
  have hlocal : Summable (fun j => localizedCrossGramBound b 0 0 (Q j)) :=
    (hasSum_fintype _).summable
  obtain ⟨L, _, hT, _, htail⟩ := law b 0 0 Q hQ hresolution hlocalHS hlocalHS hlocal
  have hbad : ‖ofOperator (star (0 : H →L[ℂ] H) * 0) hT - ∑ j ∈ ∅, L j‖ ≤ -1 :=
    htail ∅
  linarith [norm_nonneg (ofOperator (star (0 : H →L[ℂ] H) * 0) hT - ∑ j ∈ ∅, L j)]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) le_rfl
  norm_num at hbad

def sourceRegistration :
    Registration arena.{u,v} (type_of% @hasSum_localized_cross_gram.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasSum_localized_cross_gram, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasSum_localized_cross_gram.{u,v}) (Realization signature) Unit Unit where
  unitName := `TraceClass.hasSum_localized_cross_gram.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedCrossGram.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.LocalizedCrossGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedCrossGram
