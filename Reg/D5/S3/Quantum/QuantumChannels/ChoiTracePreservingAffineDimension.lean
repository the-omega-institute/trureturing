import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension

/-! Source-bound audit of the Choi identity-marginal criterion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension

open _root_.ChoiTracePreservingAffineDimension
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

/-- The source readout uses the output enumeration and the input equality test. -/
abbrev Indices := Σ a : Type u, Σ b : Type v, Σ _ : Fintype b, DecidableEq a

abbrev signature : Signature where
  Params := Indices.{u, v}
  State p := MatrixMap p.1 p.2.1 ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.1 p.1 ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev sourceObservation (p : Indices.{u, v}) (F : MatrixMap p.1 p.2.1 ℂ) :=
  letI := p.2.2.1
  letI := p.2.2.2
  F.choi_matrix.traceLeft

def actual : Realization signature.{u, v} :=
  realize _ (fun _ p F => sourceObservation p F) (fun e => nomatch e)

def rejected : Realization signature.{u, v} :=
  realize _ (fun _ p _ => letI := p.2.2.2; (1 : Matrix p.1 p.1 ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {a : Type u} {b : Type v} [Fintype a] [fb : Fintype b]
    [da : DecidableEq a] (F : MatrixMap a b ℂ),
    r.readout () ⟨a, b, fb, da⟩ F = 1 ↔ ∀ X : Matrix a a ℂ, (F X).trace = X.trace

private abbrev singleton : Indices.{u, v} :=
  ⟨ULift.{u} (Fin 1), ULift.{v} (Fin 1), inferInstance, inferInstance⟩

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  let p : Indices.{u, v} := singleton
  have bad := ((@law p.1 p.2.1 inferInstance p.2.2.1
    p.2.2.2 0).mp rfl) (1 : Matrix p.1 p.1 ℂ)
  simp [p, singleton, Matrix.trace] at bad

private theorem depends : ObservationalDependence signature.{u, v} actual := by
  intro i
  cases i
  let p : Indices.{u, v} := singleton
  let idMap : MatrixMap p.1 p.2.1 ℂ :=
    (Matrix.traceLinearMap p.1 ℂ ℂ).smulRight (1 : Matrix p.2.1 p.2.1 ℂ)
  refine ⟨p, 0, idMap, ?_⟩
  intro eq
  have hz := congrFun₂ eq (ULift.up 0) (ULift.up 0)
  simp [actual, realize, sourceObservation, Matrix.traceLeft, MatrixMap.choi_matrix,
    p, singleton, idMap, Matrix.trace_single_eq_same] at hz

def family : Registration arena.{u, v} (type_of% (@choi_partial_trace_eq_one_iff.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@choi_partial_trace_eq_one_iff.{u, v}, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@choi_partial_trace_eq_one_iff.{u, v}) (Realization signature.{u, v})
    (Indices.{u, v}) Unit where
  unitName := `ChoiTracePreservingAffineDimension.choi_partial_trace_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v} (fun _ p F => sourceObservation p F)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChoiTracePreservingAffineDimension
end QuantumChannels
end Quantum
end S3
end D5
end Reg

namespace Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.Fiber

open _root_.ChoiTracePreservingAffineDimension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

abbrev Coordinates := Σ a : Type u, Σ b : Type v, Fintype b

abbrev signature : Signature where
  Params := Coordinates.{u, v}
  State p := selfAdjoint (Matrix (p.2.1 × p.1) (p.2.1 × p.1) ℂ)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := selfAdjoint (Matrix p.1 p.1 ℂ)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize _ (fun _ p x => @hermitianOutputTrace p.1 p.2.1 p.2.2 x)
    (fun e => nomatch e)

def rejected : Realization signature.{u, v} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {a : Type u} {b : Type v} [Fintype a] [fb : Fintype b] [Nonempty b]
      (target : selfAdjoint (Matrix a a ℂ)),
    let T := hermitianOutputTrace a b
    Module.finrank ℝ (LinearMap.ker T) =
      (Fintype.card b * Fintype.card a) ^ 2 - (Fintype.card a) ^ 2 ∧
    ∃ origin : selfAdjoint (Matrix (b × a) (b × a) ℂ),
      r.readout () ⟨a, b, fb⟩ origin = target ∧
      {X | T X = target} = Set.range (fun h : LinearMap.ker T => origin + h.val)

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  let a := ULift.{u} (Fin 1)
  let b := ULift.{v} (Fin 1)
  let target : selfAdjoint (Matrix a a ℂ) := ⟨1, star_one _⟩
  obtain ⟨_, ⟨_, h, _⟩⟩ := @law a b inferInstance inferInstance inferInstance target
  have eq := congrArg Subtype.val h
  have z := congrFun₂ eq (ULift.up 0) (ULift.up 0)
  simpa [rejected, realize, target, a] using z

private theorem depends : ObservationalDependence signature.{u, v} actual := by
  intro i
  cases i
  let a := ULift.{u} (Fin 1)
  let b := ULift.{v} (Fin 1)
  let target : selfAdjoint (Matrix a a ℂ) := ⟨1, star_one _⟩
  obtain ⟨_, ⟨origin, h, _⟩⟩ := partial_trace_fiber (b := b) target
  refine ⟨⟨a, b, inferInstance⟩, 0, origin, ?_⟩
  change hermitianOutputTrace a b 0 ≠ hermitianOutputTrace a b origin
  rw [map_zero, h]
  intro eq
  have z := congrFun₂ (congrArg Subtype.val eq) (ULift.up 0) (ULift.up 0)
  simpa [target, a] using z

def family : Registration arena.{u, v} (type_of% (@partial_trace_fiber.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partial_trace_fiber.{u, v}, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@partial_trace_fiber.{u, v}) (Realization signature.{u, v}) (Coordinates.{u, v}) Unit where
  unitName := `ChoiTracePreservingAffineDimension.partial_trace_fiber.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.Fiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v}
    (fun _ p x => @hermitianOutputTrace p.1 p.2.1 p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fiber
end ChoiTracePreservingAffineDimension
end QuantumChannels
end Quantum
end S3
end D5
end Reg

namespace Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.MapFiber

open _root_.ChoiTracePreservingAffineDimension
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

abbrev Indices := Σ a : Type u, Σ b : Type v, DecidableEq a

abbrev signature : Signature where
  Params := Indices.{u, v}
  State p := MatrixMap p.1 p.2.1 ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix (p.2.1 × p.1) (p.2.1 × p.1) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev sourceObservation (p : Indices.{u, v}) (F : MatrixMap p.1 p.2.1 ℂ) :=
  letI := p.2.2
  F.choi_matrix

def actual : Realization signature.{u, v} :=
  realize _ (fun _ p F => sourceObservation p F) (fun e => nomatch e)

def erased : Realization signature.{u, v} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law q := ∀ {a : Type u} {b : Type v} [Fintype a] [Fintype b] [Nonempty b]
      [da : DecidableEq a],
    let T := hermitianOutputTrace a b
    Module.finrank ℝ (LinearMap.ker T) =
      (Fintype.card b * Fintype.card a) ^ 2 - (Fintype.card a) ^ 2 ∧
    ∃ origin : selfAdjoint (Matrix (b × a) (b × a) ℂ),
      {J | ∃ F : MatrixMap a b ℂ, q.readout () ⟨a, b, da⟩ F = J.val ∧
        ∀ X : Matrix a a ℂ, (F X).trace = X.trace} =
      Set.range (fun h : LinearMap.ker T => origin + h.val)

private abbrev a := ULift.{u} (Fin 1)
private abbrev b := ULift.{v} (Fin 2)

private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro law
  obtain ⟨_, origin, eq⟩ := @law a b inferInstance inferInstance inferInstance inferInstance
  let i : b × a := (ULift.up 0, ULift.up 0)
  let j : b × a := (ULift.up 1, ULift.up 0)
  let d : b × a → ℂ := fun k => if k = i then 1 else if k = j then -1 else 0
  let H : selfAdjoint (Matrix (b × a) (b × a) ℂ) :=
    ⟨Matrix.diagonal d, Matrix.isHermitian_diagonal_iff.mpr (fun k => by
      by_cases h : k = i
      · simp [d, h]
      · by_cases h' : k = j
        · have hji : j ≠ i := fun e => h (h'.trans e)
          simpa only [d, h', hji, ite_false, ite_true] using (IsSelfAdjoint.one (R := ℂ)).neg
        · simp [d, h, h'])⟩
  have htrace : hermitianOutputTrace a b H = 0 := by
    apply Subtype.ext
    ext u v
    have hu : u = ULift.up 0 := Subsingleton.elim _ _
    have hv : v = ULift.up 0 := Subsingleton.elim _ _
    subst u v
    change (∑ k : b, Matrix.diagonal d (k, ULift.up 0) (k, ULift.up 0)) = 0
    rw [← Equiv.sum_comp (Equiv.ulift : b ≃ Fin 2).symm]
    norm_num [Fin.sum_univ_two, d, i, j]
  let h : LinearMap.ker (hermitianOutputTrace a b) := ⟨H, htrace⟩
  have origin_zero : origin.val = 0 := by
    have ho : origin ∈ Set.range (fun k : LinearMap.ker (hermitianOutputTrace a b) =>
        origin + k.val) := ⟨0, add_zero origin⟩
    rw [← eq] at ho
    obtain ⟨_, hz, _⟩ := ho
    exact hz.symm
  have moved : origin + H ∈ Set.range (fun k : LinearMap.ker (hermitianOutputTrace a b) =>
      origin + k.val) := ⟨h, rfl⟩
  rw [← eq] at moved
  obtain ⟨_, hz, _⟩ := moved
  change (0 : Matrix (b × a) (b × a) ℂ) = origin.val + H.val at hz
  rw [origin_zero, zero_add] at hz
  have hi := congrFun₂ hz i i
  simp [H, d] at hi

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro role
  cases role
  let p : Indices.{u, v} := ⟨a, b, inferInstance⟩
  let F : MatrixMap a b ℂ := (Matrix.traceLinearMap a ℂ ℂ).smulRight (1 : Matrix b b ℂ)
  refine ⟨p, 0, F, ?_⟩
  intro eq
  have z := congrFun₂ eq (ULift.up 0, ULift.up 0) (ULift.up 0, ULift.up 0)
  simp [actual, realize, sourceObservation, MatrixMap.choi_matrix, F,
    Matrix.trace_single_eq_same] at z

def family : Registration arena.{u, v} (type_of% (@trace_preserving_choi_fiber.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_preserving_choi_fiber, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@trace_preserving_choi_fiber.{u, v}) (Realization signature.{u, v})
    (Indices.{u, v}) Unit where
  unitName := `ChoiTracePreservingAffineDimension.trace_preserving_choi_fiber.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.MapFiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v} (fun _ p F => sourceObservation p F)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.ChoiTracePreservingAffineDimension.MapFiber

