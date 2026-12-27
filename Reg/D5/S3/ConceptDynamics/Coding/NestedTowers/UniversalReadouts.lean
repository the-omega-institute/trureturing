import D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the fibre count and of the number of towers of a period for the unanimity
readout, of the body map of a tile, and of the mass that a shift-invariant measure gives to the
towers that fill but are not full. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts

open _root_.D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Set SymbolicDynamics SymbolicDynamics.FullShift MeasureTheory

noncomputable section

universe u

/-- Parameters of the unanimity readout: index set, its enumeration, the colour and the hidden
index. -/
abbrev AllEqParams := Σ I : Type u, Σ _ : Fintype I, Σ _ : Bool, I

/-- The body sequence that is full of `true` up to time `0` and empty of it afterwards. -/
private def fillThenEmpty : ℤ → Body Bool (⟨false⟩ : ULift.{u} Bool) :=
  fun k => if k ≤ 0 then fun _ _ => true else fun _ _ => false

private theorem fillThenEmpty_mem :
    fillThenEmpty.{u} ∈ {b | ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull true (b k)} :=
  ⟨0, fun k hk _ _ => by simp [fillThenEmpty, hk]⟩

/-! ### The fibre count over a body sequence -/

private abbrev fibreSignature :=
  signature AllEqParams.{u} (fun p => ℤ → Body Bool p.2.2.2) (fun _ => ℕ)

private def fibreActual : Realization fibreSignature.{u} :=
  realize fibreSignature (fun _ p b => (bodyFibre p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) b).ncard)
    (fun e => nomatch e)

private def fibreErased : Realization fibreSignature.{u} :=
  realize fibreSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev fibreArena : Arena where
  signature := fibreSignature.{u}
  Law R := ∀ {I : Type u} [fI : Fintype I] (c : Bool) (i₀ : I),
    (∀ b : ℤ → Body Bool i₀,
      (R.readout () ⟨I, fI, c, i₀⟩ b = 2 ↔ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)) ∧
      ((bodyFibre i₀ (allEq c) b).ncard = 1 ↔ ¬ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k))) ∧
    (∀ (b : ℤ → Body Bool i₀) (w w' : ℤ → I → I → Bool), w ∈ bodyFibre i₀ (allEq c) b →
      w' ∈ bodyFibre i₀ (allEq c) b → w ≠ w' → ∀ s : WithTop ℤ,
      IsLUB ((fun j : ℤ => (j : WithTop ℤ)) '' {j₀ | ∀ k ≤ j₀, BodyFull c (b k)}) s →
      ∀ (k : ℤ) (i j : I), w k i j ≠ w' k i j ↔ i = i₀ ∧ j = i₀ ∧ (k : WithTop ℤ) ≤ s + 2) ∧
    (∀ w : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → ∀ k : ℤ,
      w k i₀ i₀ = c ↔ TileFull c (w (k - 2))) ∧
    (∀ w w' : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → IsTower i₀ (allEq c) w' → ∀ k : ℤ,
      body i₀ (w k) = body i₀ (w' k) → body i₀ (w (k - 1)) = body i₀ (w' (k - 1)) →
      (TileFull c (w (k - 2)) ↔ TileFull c (w' (k - 2))) → w k = w' k)

private theorem fibreErased_rejected : ¬ fibreArena.{u}.Law fibreErased := by
  intro h
  have h2 := (((h (I := PUnit.{u + 1}) true PUnit.unit).1 fun _ _ _ => true).1).2
    ⟨0, fun _ _ _ _ => rfl⟩
  have h2' : (0 : ℕ) = 2 := h2
  exact absurd h2' (by decide)

private theorem fibreDependence : ObservationalDependence fibreSignature.{u} fibreActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, inferInstance, true, ⟨false⟩⟩, fun _ _ _ => true, fun _ _ _ => false,
    ?_⟩
  change (bodyFibre _ (allEq true) _).ncard ≠ (bodyFibre _ (allEq true) _).ncard
  have hf := fibre_allEq (I := ULift.{u} Bool) true ⟨false⟩
  rw [((hf.1 fun _ _ _ => true).1).2 ⟨0, fun _ _ _ _ => rfl⟩,
    ((hf.1 fun _ _ _ => false).2).2 fun ⟨j₀, hj⟩ =>
      Bool.false_ne_true (hj j₀ le_rfl ⟨⟨true⟩, by decide⟩ ⟨true⟩)]
  decide

def fibreSource : Registration fibreArena.{u} (type_of% @fibre_allEq.{u}) where
  actual := fibreActual
  bridge := Iff.rfl
  variation := ⟨@fibre_allEq, fibreErased, fibreErased_rejected⟩
  sensitivity := sensitivity fibreArena.Law fibreActual fibreErased fibreErased_rejected
  dependence := fibreDependence

def fibreAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fibre_allEq.{u}) (Realization fibreSignature.{u}) Unit Unit where
  unitName := .str ``fibre_allEq "audit"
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
  readout := some (realize fibreSignature
    (fun _ p b => (bodyFibre p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) b).ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg", "fn",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of towers of a period -/

private abbrev periodSignature := signature AllEqParams.{u} (fun _ => ℕ) (fun _ => ℕ∞)

private def periodActual : Realization periodSignature.{u} :=
  realize periodSignature
    (fun _ p n => {w : ℤ → p.1 → p.1 → Bool |
      IsTower p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) w ∧ ∀ k, w (k + n) = w k}.encard)
    (fun e => nomatch e)

private def periodErased : Realization periodSignature.{u} :=
  realize periodSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature.{u}
  Law F := ∀ {I : Type u} [fI : Fintype I] (c : Bool) (i₀ : I),
    (∀ n : ℕ, 1 ≤ n → F.readout () ⟨I, fI, c, i₀⟩ n =
        ((2 ^ (Fintype.card I * (Fintype.card I - 1))) ^ n + 1 : ℕ)) ∧
    (∀ z : ℂ, ‖z‖ < ((2 : ℝ) ^ (Fintype.card I * (Fintype.card I - 1)))⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → Bool |
            IsTower i₀ (allEq c) w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S = ((1 - 2 ^ (Fintype.card I * (Fintype.card I - 1)) * z) * (1 - z))⁻¹) ∧
    (∀ L : ℕ, 1 ≤ L → (layerStacks i₀ (allEq c) L).ncard =
      2 ^ Fintype.card I * (2 ^ (Fintype.card I * (Fintype.card I - 1))) ^ L) ∧
    Filter.Tendsto (fun L : ℕ => Real.log (layerStacks i₀ (allEq (I := I) c) L).ncard / L)
      Filter.atTop (nhds (Fintype.card I * (Fintype.card I - 1) * Real.log 2)) ∧
    ∀ R : ℕ, ¬ Conjugate (towerShift i₀ (allEq c)) (fullShift (Fin R) ℤ)

private theorem periodErased_rejected : ¬ periodArena.{u}.Law periodErased := by
  intro h
  have h0 := (h (I := PUnit.{u + 1}) true PUnit.unit).1 1 le_rfl
  have h0' : (0 : ℕ∞) = (((2 ^ (Fintype.card PUnit.{u + 1} * (Fintype.card PUnit.{u + 1} - 1))) ^
      1 + 1 : ℕ) : ℕ∞) := h0
  exact (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) h0'.symm

private theorem periodDependence : ObservationalDependence periodSignature.{u}
    periodActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, inferInstance, true, ⟨false⟩⟩, 1, 2, fun h => ?_⟩
  have h1 := (periodic_towers_allEq (I := ULift.{u} Bool) true ⟨false⟩).1 1 le_rfl
  have h2 := (periodic_towers_allEq (I := ULift.{u} Bool) true ⟨false⟩).1 2 (by decide)
  have h3 := h1.symm.trans (h.trans h2)
  norm_num [Fintype.card_ulift] at h3

def periodSource : Registration periodArena.{u} (type_of% @periodic_towers_allEq.{u}) where
  actual := periodActual
  bridge := Iff.rfl
  variation := ⟨@periodic_towers_allEq, periodErased, periodErased_rejected⟩
  sensitivity := sensitivity periodArena.Law periodActual periodErased periodErased_rejected
  dependence := periodDependence

def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@periodic_towers_allEq.{u}) (Realization periodSignature.{u}) Unit Unit where
  unitName := .str ``periodic_towers_allEq "audit"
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
    (fun _ p n => {w : ℤ → p.1 → p.1 → Bool |
      IsTower p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) w ∧ ∀ k, w (k + n) = w k}.encard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The body map of a tile -/

private abbrev BodyParams := Σ I : Type u, I

private abbrev bodySignature :=
  signature BodyParams.{u} (fun p => p.1 → p.1 → Bool) (fun p => Body Bool p.2)

private def bodyActual : Realization bodySignature.{u} :=
  realize bodySignature (fun _ p t => body p.2 t) (fun e => nomatch e)

/-- The body map that forgets the tile and reports the full body. -/
private def bodyErased : Realization bodySignature.{u} :=
  realize bodySignature (fun _ _ _ => fun _ _ => true) (fun e => nomatch e)

private abbrev bodyArena : Arena where
  signature := bodySignature.{u}
  Law R := ∀ {I : Type u} [Fintype I] (c : Bool) (i₀ : I),
    (unfilledShift c i₀).carrier = {w | IsTower i₀ (allEq c) w ∧ ∀ k, w k i₀ i₀ = !c} ∧
    (∃ e : (unfilledShift c i₀).carrier ≃ₜ (fullShift (Body Bool i₀) ℤ).carrier,
      (∀ w k, (e w : ℤ → Body Bool i₀) k = body i₀ ((w : ℤ → I → I → Bool) k)) ∧
      ∀ w : (unfilledShift c i₀).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → Bool), (unfilledShift c i₀).mapsTo 1 w.2⟩ :
          ℤ → Body Bool i₀) = shift 1 (e w : ℤ → Body Bool i₀)) ∧
    (∀ n : ℤ, MapsTo (shift n) {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}) ∧
    (∀ w : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → ∀ k, TileFull c (w k) →
      ∀ j ≤ k, TileFull c (w j)) ∧
    BijOn (fun (w : ℤ → I → I → Bool) k => R.readout () ⟨I, i₀⟩ (w k))
      {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {b | ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)}

private theorem bodyErased_rejected : ¬ bodyArena.{u}.Law bodyErased := by
  intro h
  obtain ⟨w, -, hw⟩ :=
    (h (I := ULift.{u} Bool) true ⟨false⟩).2.2.2.2.2.2 fillThenEmpty_mem
  have h1 : true = false := congrFun (congrFun (congrFun hw 1) ⟨⟨true⟩, by decide⟩) ⟨true⟩
  exact absurd h1 (by decide)

private theorem bodyDependence : ObservationalDependence bodySignature.{u} bodyActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ⟨false⟩⟩, fun _ _ => true, fun _ _ => false, fun h => ?_⟩
  exact absurd (congrFun (congrFun h ⟨⟨true⟩, by decide⟩) ⟨true⟩) (by decide)

def bodySource : Registration bodyArena.{u} (type_of% @split_allEq.{u}) where
  actual := bodyActual
  bridge := Iff.rfl
  variation := ⟨@split_allEq, bodyErased, bodyErased_rejected⟩
  sensitivity := sensitivity bodyArena.Law bodyActual bodyErased bodyErased_rejected
  dependence := bodyDependence

def bodyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_allEq.{u}) (Realization bodySignature.{u}) Unit Unit where
  unitName := .str ``split_allEq "audit"
  realizationName := ``bodySource
  realizationSource := none
  generated := false
  arena := .source ⟨bodyArena⟩
  objectArena := .source ⟨bodyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bodyArena ⟨bodySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bodySignature (fun _ p t => body p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "fn", "arg", "body",
        "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The mass of the towers that fill but are not full -/

private abbrev massSignature := signature AllEqParams.{u}
  (fun p => Measure (ℤ → p.1 → p.1 → Bool)) (fun _ => ENNReal)

private def massActual : Realization massSignature.{u} :=
  realize massSignature
    (fun _ p μ => μ {w | IsTower p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) w ∧
      (∃ k, TileFull p.2.2.1 (w k)) ∧ ¬ ∀ k, TileFull p.2.2.1 (w k)}) (fun e => nomatch e)

private def massErased : Realization massSignature.{u} :=
  realize massSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev massArena : Arena where
  signature := massSignature.{u}
  Law R := ∀ {I : Type u} [fI : Fintype I] (c : Bool) (i₀ : I) (μ : Measure (ℤ → I → I → Bool))
    [IsFiniteMeasure μ], MeasurePreserving (shift (1 : ℤ)) μ μ →
    R.readout () ⟨I, fI, c, i₀⟩ μ = 0

private theorem massErased_rejected : ¬ massArena.{u}.Law massErased := by
  intro h
  have h1 := h (I := PUnit.{u + 1}) true PUnit.unit 0
    ⟨Measurable.of_eval fun k => measurable_pi_apply (1 + k), Measure.map_zero _⟩
  have h1' : (1 : ENNReal) = 0 := h1
  exact one_ne_zero h1'

private theorem massDependence : ObservationalDependence massSignature.{u} massActual := by
  rintro ⟨⟩
  obtain ⟨w, ⟨hw, hfull⟩, hwb⟩ :=
    ((split_allEq (I := ULift.{u} Bool) true ⟨false⟩).2.2.2.2).2.2 fillThenEmpty_mem
  have hnot : ¬ ∀ k, TileFull true (w k) := fun hall => by
    have h1 : w 1 ⟨true⟩ ⟨true⟩ = false :=
      congrFun (congrFun (congrFun hwb 1) ⟨⟨true⟩, by decide⟩) ⟨true⟩
    rw [hall 1 ⟨true⟩ ⟨true⟩] at h1
    exact absurd h1 (by decide)
  have hmem : w ∈ {w : ℤ → ULift.{u} Bool → ULift.{u} Bool → Bool | IsTower ⟨false⟩ (allEq true) w ∧
      (∃ k, TileFull true (w k)) ∧ ¬ ∀ k, TileFull true (w k)} := ⟨hw, hfull, hnot⟩
  refine ⟨⟨ULift.{u} Bool, inferInstance, true, ⟨false⟩⟩, 0, Measure.dirac w, fun h => ?_⟩
  have h' : (0 : Measure (ℤ → ULift.{u} Bool → ULift.{u} Bool → Bool))
      {w | IsTower ⟨false⟩ (allEq true) w ∧ (∃ k, TileFull true (w k)) ∧ ¬ ∀ k, TileFull true (w k)} =
    Measure.dirac w
      {w | IsTower ⟨false⟩ (allEq true) w ∧ (∃ k, TileFull true (w k)) ∧ ¬ ∀ k, TileFull true (w k)} :=
    h
  rw [Measure.dirac_apply_of_mem hmem, Measure.coe_zero, Pi.zero_apply] at h'
  exact zero_ne_one h'

def massSource : Registration massArena.{u} (type_of% @measure_filled_not_full.{u}) where
  actual := massActual
  bridge := Iff.rfl
  variation := ⟨@measure_filled_not_full, massErased, massErased_rejected⟩
  sensitivity := sensitivity massArena.Law massActual massErased massErased_rejected
  dependence := massDependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@measure_filled_not_full.{u}) (Realization massSignature.{u}) Unit Unit where
  unitName := .str ``measure_filled_not_full "audit"
  realizationName := ``massSource
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature
    (fun _ p μ => μ {w | IsTower p.2.2.2 (@allEq p.1 p.2.1 p.2.2.1) w ∧
      (∃ k, TileFull p.2.2.1 (w k)) ∧ ¬ ∀ k, TileFull p.2.2.1 (w k)}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
