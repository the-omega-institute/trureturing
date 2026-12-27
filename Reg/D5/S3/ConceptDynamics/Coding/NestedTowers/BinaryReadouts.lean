import D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits

/-! Observations of the fibre count over a body sequence and of the number of towers of a period
for binary readouts, and of the parity readout. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts

open _root_.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open LeanInformationAudit
open Set SymbolicDynamics SymbolicDynamics.FullShift

noncomputable section

universe u

/-- Parameters of a binary tower system: index set, hidden index and readout. -/
abbrev BoolParams := Σ I : Type u, Σ _ : I, (I → Bool) → Bool

/-! ### Shared examples -/

/-- The conjunction of the two entries of a binary word over `ULift Bool`. -/
private def andBool : (ULift.{u} Bool → Bool) → Bool := fun t => t ⟨false⟩ && t ⟨true⟩

private theorem feed_andBool_true_bijective :
    Function.Bijective (feed (⟨false⟩ : ULift.{u} Bool) andBool fun _ _ => true) := by
  have : feed (⟨false⟩ : ULift.{u} Bool) andBool (fun _ _ => true) = id := funext fun a => by
    cases a <;> rfl
  rw [this]
  exact Function.bijective_id

private theorem feed_andBool_false_not_bijective :
    ¬ Function.Bijective (feed (⟨false⟩ : ULift.{u} Bool) andBool fun _ _ => false) := fun h =>
  absurd (h.1 (show feed (⟨false⟩ : ULift.{u} Bool) andBool (fun _ _ => false) true =
    feed _ andBool (fun _ _ => false) false from rfl)) (by decide)

/-- The negation of the single entry of a binary word over a one-point index set. -/
private def notBool : (PUnit.{u + 1} → Bool) → Bool := fun t => !t PUnit.unit

/-- Under the negation readout no binary tower has period one. -/
private theorem periodOne_notBool :
    {w : ℤ → PUnit.{u + 1} → PUnit.{u + 1} → Bool |
      IsTower PUnit.unit notBool w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun w ⟨hw, hp⟩ => by
    have e1 : w (0 + 1) PUnit.unit PUnit.unit = !w 0 PUnit.unit PUnit.unit := hw 0 PUnit.unit
    have e2 : w (0 + 1) PUnit.unit PUnit.unit = w 0 PUnit.unit PUnit.unit :=
      congrFun (congrFun (hp 0) PUnit.unit) PUnit.unit
    rw [e2] at e1
    generalize w 0 PUnit.unit PUnit.unit = x at e1
    cases x <;> exact absurd e1 (by decide)

/-- Under the negation readout the alternating binary tower has period two. -/
private theorem alternate_mem_periodTwo_notBool :
    (fun k _ _ => decide (k % 2 = 0) : ℤ → PUnit.{u + 1} → PUnit.{u + 1} → Bool) ∈
      {w | IsTower PUnit.unit notBool w ∧ ∀ k, w (k + ((2 : ℕ) : ℤ)) = w k} := by
  refine ⟨fun k _ => ?_, fun k => funext fun _ => funext fun _ =>
    decide_eq_decide.2 (by omega)⟩
  show decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0)
  rw [← decide_not]
  exact decide_eq_decide.2 (by omega)

/-! ### The fibre count over a binary body sequence -/

private abbrev fibreSignature :=
  signature BoolParams.{u} (fun p => ℤ → Body Bool p.2.1) (fun _ => ℕ)

private def fibreActual : Realization fibreSignature.{u} :=
  realize fibreSignature (fun _ p b => (bodyFibre p.2.1 p.2.2 b).ncard) (fun e => nomatch e)

private def fibreErased : Realization fibreSignature.{u} :=
  realize fibreSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev fibreArena : Arena where
  signature := fibreSignature.{u}
  Law R := ∀ {I : Type u} [DecidableEq I] [Finite I] (i₀ : I) (q : (I → Bool) → Bool),
    (∀ b : ℤ → Body Bool i₀,
      (R.readout () ⟨I, i₀, q⟩ b = 1 ∨ (bodyFibre i₀ q b).ncard = 2) ∧
      ((bodyFibre i₀ q b).ncard = 2 ↔ ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (feed i₀ q (b k)))) ∧
    (InjOn (fun (w : ℤ → I → I → Bool) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u') ∧
    ((∀ b, (bodyFibre i₀ q b).ncard = 2) ↔
      ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j)) ∧
    ((¬ ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u') →
      (¬ ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j)) →
      IsGδ {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
        Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
        Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 2})

private theorem fibreErased_rejected : ¬ fibreArena.{u}.Law fibreErased := by
  intro h
  let q : (PUnit.{u + 1} → Bool) → Bool := fun _ => false
  let b : ℤ → Body Bool PUnit.unit.{u + 1} := fun _ _ _ => false
  have hnb : ¬ Function.Bijective (feed PUnit.unit q (b 0)) := fun hb =>
    absurd (hb.1 (show feed PUnit.unit q (b 0) true = feed PUnit.unit q (b 0) false from rfl))
      (by decide)
  rcases ((h PUnit.unit q).1 b).1 with h0 | h2
  · have h0' : (0 : ℕ) = 1 := h0
    exact absurd h0' (by decide)
  · obtain ⟨k₀, hk⟩ := (((fibre_sizes_bool PUnit.unit q).1 b).2).1 h2
    exact hnb (hk (k₀ - 1) (by omega))

private theorem fibreDependence : ObservationalDependence fibreSignature.{u} fibreActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ⟨false⟩, andBool⟩, fun _ _ _ => true, fun _ _ _ => false, ?_⟩
  change (bodyFibre _ andBool _).ncard ≠ (bodyFibre _ andBool _).ncard
  rw [((invOn_assemble _ andBool).2.2 _).2, ((invOn_assemble _ andBool).2.2 _).2]
  exact ncard_orbits_const_ne _ feed_andBool_true_bijective feed_andBool_false_not_bijective

def fibreSource : Registration fibreArena.{u} (type_of% @fibre_sizes_bool.{u}) where
  actual := fibreActual
  bridge := Iff.rfl
  variation := ⟨@fibre_sizes_bool, fibreErased, fibreErased_rejected⟩
  sensitivity := sensitivity fibreArena.Law fibreActual fibreErased fibreErased_rejected
  dependence := fibreDependence

def fibreAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fibre_sizes_bool.{u}) (Realization fibreSignature.{u}) Unit Unit where
  unitName := .str ``fibre_sizes_bool "audit"
  realizationName := ``fibreSource
  realizationSource := none
  generated := false
  arena := .source ⟨fibreArena⟩
  objectArena := .source ⟨fibreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fibreArena ⟨fibreSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fibreSignature (fun _ p b => (bodyFibre p.2.1 p.2.2 b).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of binary towers of a period -/

private abbrev periodSignature := signature BoolParams.{u} (fun _ => ℕ) (fun _ => ℕ)

private def periodActual : Realization periodSignature.{u} :=
  realize periodSignature
    (fun _ p n => {w : ℤ → p.1 → p.1 → Bool | IsTower p.2.1 p.2.2 w ∧ ∀ k, w (k + n) = w k}.ncard)
    (fun e => nomatch e)

private def periodErased : Realization periodSignature.{u} :=
  realize periodSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature.{u}
  Law F := ∀ {I : Type u} [DecidableEq I] [Finite I] (i₀ : I) (q : (I → Bool) → Bool),
    (∀ n : ℕ, 1 ≤ n →
      {w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.Finite ∧
      (F.readout () ⟨I, i₀, q⟩ n : ℤ) =
        (Nat.card (Body Bool i₀) : ℤ) ^ n + signedCount i₀ q ^ n) ∧
    (∀ z : ℂ, ‖z‖ < (Nat.card (Body Bool i₀) : ℝ)⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S = ((1 - Nat.card (Body Bool i₀) * z) * (1 - signedCount i₀ q * z))⁻¹) ∧
    ((∃ R : ℕ, Conjugate (towerShift i₀ q) (fullShift (Fin R) ℤ)) ↔ signedCount i₀ q = 0) ∧
    (signedCount i₀ q = 0 →
      Conjugate (towerShift i₀ q) (fullShift (Fin (Nat.card (Body Bool i₀))) ℤ))

private theorem periodErased_rejected : ¬ periodArena.{u}.Law periodErased := by
  intro h
  let q : (PUnit.{u + 1} → Bool) → Bool := fun _ => false
  have h0 := ((h PUnit.unit q).1 2 (by decide)).2
  change ((0 : ℕ) : ℤ) = _ at h0
  have hc : Nat.card (Body Bool PUnit.unit.{u + 1}) = 1 := by rw [card_body]; simp
  rw [hc] at h0
  have := sq_nonneg (signedCount PUnit.unit q)
  push_cast at h0
  linarith

private theorem periodDependence : ObservationalDependence periodSignature.{u}
    periodActual := by
  rintro ⟨⟩
  refine ⟨⟨PUnit.{u + 1}, PUnit.unit, notBool⟩, 1, 2, fun h => ?_⟩
  change {w | IsTower PUnit.unit notBool w ∧ ∀ k, w (k + ((1 : ℕ) : ℤ)) = w k}.ncard =
    {w | IsTower PUnit.unit notBool w ∧ ∀ k, w (k + ((2 : ℕ) : ℤ)) = w k}.ncard at h
  rw [periodOne_notBool, ncard_empty] at h
  have hfin := ((periodic_towers_bool PUnit.unit notBool.{u}).1 2 (by decide)).1
  exact ((ncard_pos hfin).2 ⟨_, alternate_mem_periodTwo_notBool⟩).ne h

def periodSource : Registration periodArena.{u} (type_of% @periodic_towers_bool.{u}) where
  actual := periodActual
  bridge := Iff.rfl
  variation := ⟨@periodic_towers_bool, periodErased, periodErased_rejected⟩
  sensitivity := sensitivity periodArena.Law periodActual periodErased periodErased_rejected
  dependence := periodDependence

def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@periodic_towers_bool.{u}) (Realization periodSignature.{u}) Unit Unit where
  unitName := .str ``periodic_towers_bool "audit"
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
    (fun _ p n => {w : ℤ → p.1 → p.1 → Bool | IsTower p.2.1 p.2.2 w ∧ ∀ k, w (k + n) = w k}.ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "fn",
        "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The parity readout -/

private abbrev parityParams := Σ I : Type u, Fintype I

private abbrev paritySignature := signature parityParams.{u} (fun p => p.1 → Bool) (fun _ => Bool)

private def parityActual : Realization paritySignature.{u} :=
  realize paritySignature (fun _ p u => @parity p.1 p.2 u) (fun e => nomatch e)

private def parityErased : Realization paritySignature.{u} :=
  realize paritySignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev parityArena : Arena where
  signature := paritySignature.{u}
  Law R := ∀ {I : Type u} [DecidableEq I] [fI : Fintype I] (i₀ : I),
    (∀ b, (bodyFibre i₀ (R.readout () ⟨I, fI⟩) b).ncard = 2) ∧
      (signedCount i₀ (parity (I := I)) = 0 ↔ 2 ≤ Fintype.card I) ∧
      (2 ≤ Fintype.card I → Conjugate (towerShift i₀ (parity (I := I)))
        (fullShift (Fin (Nat.card (Body Bool i₀))) ℤ))

private theorem parityErased_rejected : ¬ parityArena.{u}.Law parityErased := by
  intro h
  have h2 := (h (⟨false⟩ : ULift.{u} Bool)).1 fun _ _ _ => false
  obtain ⟨k₀, hk⟩ :=
    (((fibre_sizes_bool (⟨false⟩ : ULift.{u} Bool) fun _ => false).1 fun _ _ _ => false).2).1 h2
  exact absurd ((hk (k₀ - 1) (by omega)).1
    (show feed (⟨false⟩ : ULift.{u} Bool) (fun _ => false) (fun _ _ => false) true =
      feed _ (fun _ => false) (fun _ _ => false) false from rfl)) (by decide)

private theorem parityDependence : ObservationalDependence paritySignature.{u} parityActual := by
  rintro ⟨⟩
  refine ⟨⟨PUnit.{u + 1}, inferInstance⟩, fun _ => true, fun _ => false, ?_⟩
  decide

def paritySource : Registration parityArena.{u} (type_of% @parity_two_to_one.{u}) where
  actual := parityActual
  bridge := Iff.rfl
  variation := ⟨@parity_two_to_one, parityErased, parityErased_rejected⟩
  sensitivity := sensitivity parityArena.Law parityActual parityErased parityErased_rejected
  dependence := parityDependence

def parityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parity_two_to_one.{u}) (Realization paritySignature.{u}) Unit Unit where
  unitName := .str ``parity_two_to_one "audit"
  realizationName := ``paritySource
  realizationSource := none
  generated := false
  arena := .source ⟨parityArena⟩
  objectArena := .source ⟨parityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parityArena ⟨paritySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paritySignature (fun _ p u => @parity p.1 p.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
