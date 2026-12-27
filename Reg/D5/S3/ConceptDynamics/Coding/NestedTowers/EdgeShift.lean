import D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

/-! Observations of a row of the transfer matrix, of the number of towers of a period, and of
the traces of the powers of the transfer matrix. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift

open _root_.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open LeanInformationAudit
open Set SymbolicDynamics SymbolicDynamics.FullShift

-- The library cited by the registered module makes classical decidability a global instance.
-- This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

noncomputable section

universe u v

set_option linter.checkUnivs false

/-! ### Shared examples -/

/-- The readout of the single entry of a word over a one-point index set. -/
private def idLetter : (PUnit.{v + 1} → ULift.{u} Bool) → ULift.{u} Bool := fun t => t PUnit.unit

/-- Under the negation readout no tower has period one. -/
private theorem periodOne_notLetter :
    {w : ℤ → PUnit.{v + 1} → PUnit.{v + 1} → ULift.{u} Bool |
      IsTower PUnit.unit notLetter w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun w ⟨hw, hp⟩ => by
    have e1 : w (0 + 1) PUnit.unit PUnit.unit = ⟨!(w 0 PUnit.unit PUnit.unit).down⟩ :=
      hw 0 PUnit.unit
    have e2 : w (0 + 1) PUnit.unit PUnit.unit = w 0 PUnit.unit PUnit.unit :=
      congrFun (congrFun (hp 0) PUnit.unit) PUnit.unit
    rw [e2] at e1
    generalize w 0 PUnit.unit PUnit.unit = x at e1
    rcases x with ⟨_ | _⟩ <;> exact absurd e1 (by decide)

/-- Under the negation readout the alternating tower has period two. -/
private theorem alternate_mem_periodTwo :
    (fun k _ _ => alternate k : ℤ → PUnit.{v + 1} → PUnit.{v + 1} → ULift.{u} Bool) ∈
      {w | IsTower PUnit.unit notLetter w ∧ ∀ k, w (k + ((2 : ℕ) : ℤ)) = w k} :=
  ⟨isTower_notLetter, fun k => funext fun _ => funext fun _ =>
    congrArg ULift.up (decide_eq_decide.2 (by omega))⟩

/-! ### A row of the transfer matrix -/

private abbrev rowSignature := signature FeedParams.{u, v} (fun p => p.1) (fun p => p.1 → ℕ)

private def rowActual : Realization rowSignature.{u, v} :=
  realize rowSignature (fun _ p a => transfer (@feed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) a)
    (fun e => nomatch e)

private def rowErased : Realization rowSignature.{u, v} :=
  realize rowSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev rowArena : Arena where
  signature := rowSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [Finite I] [dI : DecidableEq I] [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] (i₀ : I) (q : (I → A) → A),
    Conjugate (towerShift i₀ q) (edgeShift (transfer (feed i₀ q))) ∧
      ∀ a, ∑ a', R.readout () ⟨A, I, dI, i₀, q⟩ a a' = Nat.card (Body A i₀)

private theorem rowErased_rejected : ¬ rowArena.{u, v}.Law rowErased := by
  intro h
  have h1 := (h PUnit.unit (fun _ => PUnit.unit : (PUnit.{v + 1} → PUnit.{u + 1}) →
    PUnit.{u + 1})).2 PUnit.unit
  change ∑ _a' : PUnit.{u + 1}, (0 : ℕ) = _ at h1
  rw [Nat.card_unique, Finset.sum_const_zero] at h1
  exact absurd h1 (by decide)

private theorem rowDependence : ObservationalDependence rowSignature.{u, v} rowActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, inferInstance, PUnit.unit, idLetter⟩, ⟨true⟩, ⟨false⟩,
    fun h => ?_⟩
  have h1 := congrFun h ⟨true⟩
  change Nat.card {b : Body (ULift.{u} Bool) PUnit.unit.{v + 1} //
      feed PUnit.unit idLetter b ⟨true⟩ = ⟨true⟩} =
    Nat.card {b : Body (ULift.{u} Bool) PUnit.unit.{v + 1} //
      feed PUnit.unit idLetter b ⟨false⟩ = ⟨true⟩} at h1
  have hempty : IsEmpty {b : Body (ULift.{u} Bool) PUnit.unit.{v + 1} //
      feed PUnit.unit idLetter b ⟨false⟩ = ⟨true⟩} := ⟨fun ⟨_, hb⟩ => by
    have hb' : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ := hb
    exact absurd hb' (by decide)⟩
  have : Nonempty {b : Body (ULift.{u} Bool) PUnit.unit.{v + 1} //
      feed PUnit.unit idLetter b ⟨true⟩ = ⟨true⟩} := ⟨⟨fun _ _ => ⟨true⟩, rfl⟩⟩
  rw [@Nat.card_of_isEmpty _ hempty] at h1
  exact Nat.card_pos.ne' h1

def rowSource : Registration rowArena.{u, v} (type_of% @conjugate_towerShift_edgeShift.{u, v}) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@conjugate_towerShift_edgeShift, rowErased, rowErased_rejected⟩
  sensitivity := sensitivity rowArena.Law rowActual rowErased rowErased_rejected
  dependence := rowDependence

def rowAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjugate_towerShift_edgeShift.{u, v}) (Realization rowSignature.{u, v}) Unit Unit where
  unitName := .str ``conjugate_towerShift_edgeShift "audit"
  realizationName := ``rowSource
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature
    (fun _ p a => transfer (@feed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
    definition := none
    coordinates := #[0, 1, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "fn", "arg", "arg", "body", "fn"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of towers of a period -/

private abbrev periodSignature := signature TowerParams.{u, v} (fun _ => ℕ) (fun _ => ℕ∞)

private def periodActual : Realization periodSignature.{u, v} :=
  realize periodSignature
    (fun _ p n => {w : ℤ → p.2.1 → p.2.1 → p.1 |
      IsTower p.2.2.1 p.2.2.2 w ∧ ∀ k, w (k + n) = w k}.encard) (fun e => nomatch e)

private def periodErased : Realization periodSignature.{u, v} :=
  realize periodSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [Finite I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (i₀ : I) (q : (I → A) → A),
    (∀ n : ℕ, 1 ≤ n → R.readout () ⟨A, I, i₀, q⟩ n = ((transfer (feed i₀ q) ^ n).trace : ℕ)) ∧
    ∀ z : ℂ, ‖z‖ < (Nat.card (Body A i₀) : ℝ)⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → A | IsTower i₀ q w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S =
          (Matrix.det (1 - z • (transfer (feed i₀ q)).map (Nat.cast : ℕ → ℂ)))⁻¹

private theorem periodErased_rejected : ¬ periodArena.{u, v}.Law periodErased := by
  intro h
  let q : (PUnit.{v + 1} → PUnit.{u + 1}) → PUnit.{u + 1} := fun _ => PUnit.unit
  have h0 := (h PUnit.unit q).1 1 le_rfl
  have h1 := (zeta_towers PUnit.unit q).1 1 le_rfl
  have h2 : {w : ℤ → PUnit.{v + 1} → PUnit.{v + 1} → PUnit.{u + 1} |
      IsTower PUnit.unit q w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k}.encard = 0 := h1.trans h0.symm
  rw [encard_eq_zero] at h2
  have hmem : (fun _ _ _ => PUnit.unit : ℤ → PUnit.{v + 1} → PUnit.{v + 1} → PUnit.{u + 1}) ∈
      {w | IsTower PUnit.unit q w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k} :=
    ⟨fun _ _ => rfl, fun _ => rfl⟩
  rw [h2] at hmem
  exact hmem

private theorem periodDependence : ObservationalDependence periodSignature.{u, v}
    periodActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, PUnit.unit, notLetter⟩, 1, 2, fun h => ?_⟩
  change {w | IsTower PUnit.unit notLetter w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k}.encard =
    {w | IsTower PUnit.unit notLetter w ∧ ∀ k, w (k + ((2 : ℕ) : ℤ)) = w k}.encard at h
  rw [periodOne_notLetter, encard_empty] at h
  exact (encard_ne_zero.2 ⟨_, alternate_mem_periodTwo⟩) h.symm

def periodSource : Registration periodArena.{u, v} (type_of% @zeta_towers.{u, v}) where
  actual := periodActual
  bridge := Iff.rfl
  variation := ⟨@zeta_towers, periodErased, periodErased_rejected⟩
  sensitivity := sensitivity periodArena.Law periodActual periodErased periodErased_rejected
  dependence := periodDependence

def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeta_towers.{u, v}) (Realization periodSignature.{u, v}) Unit Unit where
  unitName := .str ``zeta_towers "audit"
  realizationName := ``periodSource
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena ⟨periodSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize periodSignature
    (fun _ p n => {w : ℤ → p.2.1 → p.2.1 → p.1 |
      IsTower p.2.2.1 p.2.2.2 w ∧ ∀ k, w (k + n) = w k}.encard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The traces of the powers of the transfer matrix -/

/-- Parameters of a tower system together with the equality tests and the enumeration of the
alphabet that the transfer matrix uses. -/
abbrev TraceParams := Σ A : Type u, Σ I : Type v, Σ _ : DecidableEq I, Σ _ : Fintype A,
  Σ _ : DecidableEq A, Σ _ : I, (I → A) → A

private abbrev traceSignature := signature TraceParams.{u, v} (fun _ => ℕ) (fun _ => ℕ)

private def traceActual : Realization traceSignature.{u, v} :=
  realize traceSignature
    (fun _ p n => letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      (transfer (feed p.2.2.2.2.2.1 p.2.2.2.2.2.2) ^ n).trace) (fun e => nomatch e)

private def traceErased : Realization traceSignature.{u, v} :=
  realize traceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev traceArena : Arena where
  signature := traceSignature.{u, v}
  Law F := ∀ {A : Type u} {I : Type v} [Finite I] [dI : DecidableEq I] [fA : Fintype A]
    [dA : DecidableEq A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] (i₀ : I)
    (q : (I → A) → A),
    (∀ R : ℕ, Conjugate (towerShift i₀ q) (fullShift (Fin R) ℤ) →
      R = Nat.card (Body A i₀) ∧
        (∀ n : ℕ, 1 ≤ n → F.readout () ⟨A, I, dI, fA, dA, i₀, q⟩ n = Nat.card (Body A i₀) ^ n) ∧
        ((transfer (feed i₀ q)).map (Nat.cast : ℕ → ℤ)).charpoly =
          Polynomial.X ^ (Fintype.card A - 1) *
            (Polynomial.X - Polynomial.C (Nat.card (Body A i₀) : ℤ))) ∧
    ((∀ a a' c, transfer (feed i₀ q) a c = transfer (feed i₀ q) a' c) ∨
        InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} →
      Conjugate (towerShift i₀ q) (fullShift (Fin (Nat.card (Body A i₀))) ℤ))

private theorem traceErased_rejected : ¬ traceArena.{u, v}.Law traceErased := by
  intro h
  let q : (PUnit.{v + 1} → PUnit.{u + 1}) → PUnit.{u + 1} := fun _ => PUnit.unit
  have hc := (conjugate_fullShift_conditions PUnit.unit q).2
    (Or.inl fun a a' _ => by rw [Subsingleton.elim a a'])
  have h0 : 0 = Nat.card (Body PUnit.{u + 1} PUnit.unit.{v + 1}) ^ 1 :=
    (((h PUnit.unit q).1 _ hc).2.1) 1 le_rfl
  rw [Nat.card_unique] at h0
  exact absurd h0 (by decide)

private theorem traceDependence : ObservationalDependence traceSignature.{u, v} traceActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, inferInstance, inferInstance, inferInstance,
    PUnit.unit, notLetter⟩, 1, 2, fun h => ?_⟩
  change (transfer (feed PUnit.unit notLetter.{u, v}) ^ 1).trace =
    (transfer (feed PUnit.unit notLetter.{u, v}) ^ 2).trace at h
  have h1 := (zeta_towers PUnit.unit notLetter.{u, v}).1 1 le_rfl
  have h2 := (zeta_towers PUnit.unit notLetter.{u, v}).1 2 one_le_two
  rw [periodOne_notLetter, encard_empty, h] at h1
  rw [← h1] at h2
  exact (encard_ne_zero.2 ⟨_, alternate_mem_periodTwo⟩) h2

def traceSource : Registration traceArena.{u, v}
    (type_of% @conjugate_fullShift_conditions.{u, v}) where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨@conjugate_fullShift_conditions, traceErased, traceErased_rejected⟩
  sensitivity := sensitivity traceArena.Law traceActual traceErased traceErased_rejected
  dependence := traceDependence

def traceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjugate_fullShift_conditions.{u, v}) (Realization traceSignature.{u, v}) Unit Unit where
  unitName := .str ``conjugate_fullShift_conditions "audit"
  realizationName := ``traceSource
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature
    (fun _ p n => letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      (transfer (feed p.2.2.2.2.2.1 p.2.2.2.2.2.2) ^ n).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
    definition := none
    coordinates := #[0, 1, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "body", "body", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
