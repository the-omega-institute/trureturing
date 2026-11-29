import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The positive octagonal deficit depends on the number of incidence coordinates. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit OctagonReconstruction
open scoped BigOperators
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ m => incidenceGap m) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ m : ℕ, 0 < R.readout () () m

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  exact lt_irrefl (0 : ℝ) (h 0)

private theorem depends_on_incidence_size : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change incidenceGap 0 ≠ incidenceGap 1
  have h := incidenceGap_pos 0
  norm_num [incidenceGap] at h ⊢
  linarith

def incidenceGapPosFamily : Registration arena (type_of% (@incidenceGap_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨incidenceGap_pos, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := depends_on_incidence_size

def incidenceGapPosRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@incidenceGap_pos) (Realization sig) Type Unit where
  unitName := `OctagonReconstruction.incidenceGap_pos.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic.incidenceGapPosFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨incidenceGapPosFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => incidenceGap m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


section Balanced

universe u v

private abbrev BalanceParams := Σ I : Type v, Σ _ : Fintype I, I → ℝ

private abbrev balanceSig : Signature where
  Params := BalanceParams.{v}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def balanceActual : Realization balanceSig.{v} :=
  realize balanceSig (fun _ p w => by
    letI : Fintype p.1 := p.2.1
    exact ∑ i, w i * p.2.2 i) (fun e => nomatch e)

private def balanceRejected : Realization balanceSig.{v} :=
  realize balanceSig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev balanceLaw (F : Realization balanceSig.{v}) : Prop :=
  ∀ {R : Type u} {I : Type v} [Fintype R] [inst : Fintype I]
    (a : Matrix R I ℤ) (_ha : ∀ i, (∑ r, (a r i : ℝ)^2) ≤ 4)
    (axial : I → Bool) (v : I → ℝ)
    (_h₁ : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ r, ∑ i, (a r i : ℝ) * w i = 0) →
      (∑ i, w i * v i) ≤ ∑ i, w i * (if axial i then 1 else 2))
    (_h₂ : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ r, ∑ i, (a r i : ℝ) * w i = 0) →
      (∑ i, w i * v i) ≤ ∑ i, w i * (if axial i then Real.sqrt 2 else Real.sqrt 2))
    (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hk : ∀ r, ∑ i, (a r i : ℝ) * w i = 0),
    F.readout () ⟨I, inst, v⟩ w ≤ ((1 + Real.sqrt 2) / 2 - incidenceGap (Fintype.card R)) *
      ∑ i, w i * (if axial i then 1 else Real.sqrt 2)

private abbrev balanceArena : Arena := ⟨balanceSig.{v}, balanceLaw.{u, v}⟩

private theorem balance_rejected_law : ¬ balanceLaw.{u,v} balanceRejected := by
  intro h
  let R := ULift.{u} Empty
  let I := ULift.{v} Empty
  have hfalse := h (R := R) (I := I) 0 (by simp [I]) (fun _ => true) 0
    (by simp [I, R]) (by simp [I, R]) 0 (by simp [I, R]) (by simp [I, R])
  change (1 : ℝ) ≤ ((1 + Real.sqrt 2) / 2 - incidenceGap (Fintype.card R)) *
    ∑ _ : I, (0 : ℝ) * (if true then 1 else Real.sqrt 2) at hfalse
  norm_num [I, R] at hfalse

private theorem balance_dependence : ObservationalDependence balanceSig.{v} balanceActual := by
  intro _
  let I := ULift.{v} PUnit
  refine ⟨⟨I, inferInstance, 1⟩, 0, 1, ?_⟩
  change (∑ i : I, (0 : I → ℝ) i * (1 : I → ℝ) i) ≠
    ∑ i : I, (1 : I → ℝ) i * (1 : I → ℝ) i
  simp [I]

def balanceFamily : Registration balanceArena.{u,v}
    (type_of% (@balanced_two_square_deficit.{u,v})) where
  actual := balanceActual
  bridge := Iff.rfl
  variation := ⟨balanced_two_square_deficit, balanceRejected, balance_rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨balanceRejected, ?_, rfl, balance_rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := balance_dependence

def balanceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@balanced_two_square_deficit.{u,v}) (Realization balanceSig.{v}) Type Unit where
  unitName := `OctagonReconstruction.balanced_two_square_deficit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic.balanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSig balanceActual.readout balanceActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
    definition := none
    coordinates := #[1, 3, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Balanced



section Feasibility

universe u v

private abbrev FitParams := Σ I : Type v, I → ℝ

private abbrev fitSig : Signature where
  Params := FitParams.{v}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def fitActual : Realization fitSig.{v} :=
  realize fitSig (fun _ p i => p.2 i) (fun e => nomatch e)

private def fitRejected : Realization fitSig.{v} :=
  realize fitSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev fitLaw (F : Realization fitSig.{v}) : Prop :=
  ∀ {R : Type u} {I : Type v} [Fintype R] [Fintype I]
    (a : Matrix R I ℤ) (b : I → ℝ)
    (_hopp : ∀ i, ∃ j, ∀ r, a r j = -a r i)
    (_hbal : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ r, ∑ i, (a r i : ℝ) * w i = 0) → (∑ i, w i * b i) < 0),
    ∃ u : R → ℝ, ∀ i, F.readout () ⟨I, b⟩ i + ∑ r, u r * (a r i : ℝ) < 0

private abbrev fitArena : Arena := ⟨fitSig.{v}, fitLaw.{u, v}⟩

private theorem fit_rejected_law : ¬ fitLaw.{u,v} fitRejected := by
  intro h
  let R := ULift.{u} PUnit
  let I := ULift.{v} PUnit
  let a : Matrix R I ℤ := Matrix.of fun _ _ => 0
  have hb (w : I → ℝ) (_ : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
      (_ : ∀ r : R, ∑ i, (a r i : ℝ) * w i = 0) : (∑ i, w i * (-1)) < 0 := by
    simpa only [mul_neg, mul_one, Finset.sum_neg_distrib, hs] using (by norm_num : -(1 : ℝ) < 0)
  obtain ⟨u, hu⟩ := h (R := R) (I := I) a (fun _ => -1)
    (fun i => ⟨i, fun r => by simp [a]⟩) hb
  have hfalse := hu ⟨PUnit.unit⟩
  simp [fitRejected, realize, a] at hfalse

private theorem fit_dependence : ObservationalDependence fitSig.{v} fitActual := by
  intro _
  let I := ULift.{v} (Fin 2)
  let b (i : I) : ℝ := i.down.val
  refine ⟨⟨I, b⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  change b ⟨0⟩ ≠ b ⟨1⟩
  norm_num [b]

def fitFamily : Registration fitArena.{u,v}
    (type_of% (@exists_strict_fit_of_balanced.{u,v})) where
  actual := fitActual
  bridge := Iff.rfl
  variation := ⟨exists_strict_fit_of_balanced, fitRejected, fit_rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨fitRejected, ?_, rfl, fit_rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := fit_dependence

def fitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exists_strict_fit_of_balanced.{u,v}) (Realization fitSig.{v}) Type Unit where
  unitName := `OctagonReconstruction.exists_strict_fit_of_balanced.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic.fitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fitArena⟩
  objectArena := .source ⟨fitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fitArena ⟨fitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fitSig fitActual.readout fitActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Feasibility


end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
