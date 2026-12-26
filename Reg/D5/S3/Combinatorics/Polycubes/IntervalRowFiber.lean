import D5.S3.Combinatorics.Polycubes.IntervalRowFiber
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The real comparison used at the maximum root height in an integer edge fiber. -/

set_option autoImplicit false

open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.Polycubes.IntervalRowFiber

open _root_.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

noncomputable section

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k m : ℕ} {cover : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥cover) (r : ℕ)
    (_ : ∀ g, (changes (groupMember rows) g).card ≤ 2) (b : Fin m → ℤ)
    (_ : (boxFiber (groupEdges rows r) b (groupCapacity r)).Nonempty),
    ∃ z : ↥(groups cover) → ℤ, groupEdges rows r *ᵥ z = b ∧
      (∀ g, 0 ≤ z g ∧ z g ≤ groupCapacity r g) ∧
      ∀ y ∈ boxFiber (groupEdges rows r) b (groupCapacity r),
        R.readout () () (∑ g, y g) (∑ g, (z g : ℝ))

private theorem real_order_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro eqn
  have atZero := congrFun eqn 0
  norm_num [actual, realize] at atZero

private theorem reject_false : ¬ arena.Law rejected := by
  intro law
  let cover : Finset (Finset (Fin 0)) := {∅}
  let rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩
  let b : Fin 0 → ℤ := Fin.elim0
  have noGroups : IsEmpty ↥(groups cover) := ⟨fun g => by
    have h : groups cover = ∅ := by simp [groups]
    simpa [h] using g.property⟩
  have bound (g : ↥(groups cover)) : (changes (groupMember rows) g).card ≤ 2 :=
    isEmptyElim g
  have feasible : (0 : ↥(groups cover) → ℝ) ∈ boxFiber (groupEdges rows 0) b (groupCapacity 0) :=
    ⟨funext (fun i => Fin.elim0 i), fun g => isEmptyElim g⟩
  obtain ⟨_, _, _, bad⟩ := law rows 0 bound b ⟨0, feasible⟩
  exact bad 0 feasible

def family : Registration arena (type_of% @grouped_root_height_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grouped_root_height_attained, rejected, reject_false⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_false
  dependence := real_order_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_root_height_attained) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.IntervalRowFiber.grouped_root_height_attained.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalRowFiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalRowFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


universe u v

private abbrev maximizerArena : Arena where
  signature := signature
  Law R := ∀ {M : Type u} {N : Type v} [Fintype M] [Fintype N]
    (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ)
    (_ : A.IsTotallyUnimodular) (_ : (boxFiber A b capacity).Nonempty)
    (objective : (N → ℝ) →L[ℝ] ℝ),
    ∃ z : N → ℤ, A *ᵥ z = b ∧ (∀ j, 0 ≤ z j ∧ z j ≤ capacity j) ∧
      ∀ y ∈ boxFiber A b capacity, R.readout () () (objective y) (objective (fun j => (z j : ℝ)))

private theorem reject_maximizer_false : ¬ maximizerArena.{u,v}.Law rejected := by
  intro law
  let M := ULift.{u} (Fin 0)
  let N := ULift.{v} (Fin 0)
  let A : Matrix M N ℤ := 0
  have total : A.IsTotallyUnimodular := A.emptyRows_isTotallyUnimodular
  have h0 : (0 : N → ℝ) ∈ boxFiber A 0 0 :=
    ⟨funext (fun i => isEmptyElim i), fun j => isEmptyElim j⟩
  obtain ⟨_, _, _, no⟩ := law A 0 0 total ⟨0, h0⟩ 0
  exact no 0 h0

def maximizerFamily : Registration maximizerArena.{u,v} (type_of% @integer_maximizer.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integer_maximizer.{u,v}, rejected, reject_maximizer_false⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_maximizer_false
  dependence := real_order_dependence

def maximizerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_maximizer.{u,v}) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.Polycubes.IntervalRowFiber.integer_maximizer "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalRowFiber.maximizerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maximizerArena.{u,v}⟩
  objectArena := .source ⟨maximizerArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source maximizerArena.{u,v} ⟨maximizerFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalRowFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
