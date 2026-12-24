import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts for the shared-phase bound and the half-turn family loss. -/

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
open _root_.D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection
open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open LeanInformationAudit Quaternion

set_option autoImplicit false
noncomputable section

universe u

private abbrev ScoreParams := Σ ι : Type u, Fintype ι

private abbrev scoreSignature : Signature.{u + 1, 0, 0, 0, 0} where
  Params := ScoreParams.{u}
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev scoreReadout : Unit → ScoreParams.{u} → ℝ → ℝ :=
  fun _ _ q => 4 * (1 - q)

private def scoreActual : Realization scoreSignature.{u} :=
  realize scoreSignature.{u} scoreReadout.{u} (fun e => nomatch e)

private def scoreRejected : Realization scoreSignature.{u} :=
  realize scoreSignature.{u} (fun _ _ _ => 5) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := scoreSignature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    (u v : ι → ℍ[ℝ]) (α β : ι → ℝ)
    (_hu : ∀ i, normSq (u i).im = 1) (_hv : ∀ i, normSq (v i).im = 1)
    (_huK : ∀ i, (u i).imK = 0) (_hvK : ∀ i, (v i).imK = 0),
    let A := fun i => pulse (u i) (α i)
    let B := fun i => pulse (v i) (β i)
    rows .input A B = rows .output A B ∧
      ∃ s c, (s = .output ∨ s = .middle) ∧ c ∈ candidates (rows s A B) ∧
        (∀ r d, d ∈ candidates (rows r A B) →
          normalizedScore (rows r A B) d ≤ normalizedScore (rows s A B) c) ∧
        IsAxial (axialPhase c) ∧
        (∀ r Z, IsAxial Z →
          (∀ i, IsWorst (B i * A i) (word r (A i) (B i) Z)
            (4 * (1 - overlap (slotRelative r (A i) (B i)) Z ^ 2))) ∧
          IsFamilyWorst A B r Z (familyLoss A B r Z) ∧
          R.readout () ⟨ι, inferInstance⟩ (normalizedScore (rows s A B) c) ≤ familyLoss A B r Z) ∧
        IsFamilyWorst A B s (axialPhase c) (4 * (1 - normalizedScore (rows s A B) c))

private theorem score_rejected_fails : ¬ scoreArena.{u}.Law scoreRejected.{u} := by
  intro h
  let a : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let axis : ULift.{u} Unit → ℍ[ℝ] := fun _ => a
  let angle : ULift.{u} Unit → ℝ := fun _ => 0
  have ha : ∀ i, normSq (axis i).im = 1 := by
    intro i
    norm_num [axis, a, normSq_def']
  have haK : ∀ i, (axis i).imK = 0 := fun _ => rfl
  obtain ⟨_, s, c, _, _, _, _, bound, _⟩ := h axis axis angle angle ha ha haK haK
  have axialOne : IsAxial (1 : ℍ[ℝ]) := ⟨rfl, rfl, normSq.map_one⟩
  have bad := (bound .output 1 axialOne).2.2
  change (5 : ℝ) ≤ familyLoss (fun i => pulse (axis i) (angle i))
    (fun i => pulse (axis i) (angle i)) .output 1 at bad
  unfold familyLoss at bad
  have hscore (w : ULift.{u} Unit → ℝ × ℝ) (p : ℝ × ℝ) : 0 ≤ score w p :=
    Finset.le_inf' _ _ (fun i _ => sq_nonneg (dot (w i) p))
  linarith only [bad, hscore (rows .output (fun i => pulse (axis i) (angle i))
    (fun i => pulse (axis i) (angle i))) ((1 : ℍ[ℝ]).re, (1 : ℍ[ℝ]).imK)]

def minimaxFamily : Registration scoreArena.{u} (type_of% @common_axial_phase_minimax.{u}) where
  actual := scoreActual.{u}
  bridge := Iff.rfl
  variation := ⟨@common_axial_phase_minimax.{u}, scoreRejected.{u}, score_rejected_fails.{u}⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨scoreRejected.{u}, ?_, ?_, score_rejected_fails.{u}⟩
      · intro other h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Unit, inferInstance⟩, 0, 1, ?_⟩
    change (4 * (1 - 0) : ℝ) ≠ 4 * (1 - 1)
    norm_num

def minimaxAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_axial_phase_minimax.{u}) (Realization scoreSignature.{u}) Unit Unit where
  unitName := .str ``minimaxFamily "unit"
  realizationName := ``minimaxFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena.{u}⟩
  objectArena := .source ⟨scoreArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source scoreArena.{u} ⟨minimaxFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature.{u} scoreReadout.{u} (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev halfAxis : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private abbrev halfAxes (i : Bool) : ℍ[ℝ] :=
  ⟨0, 2 * (1 / Real.sqrt 5), if i then 1 / Real.sqrt 5 else -(1 / Real.sqrt 5), 0⟩
private abbrev halfA : Bool → ℍ[ℝ] := fun _ => pulse halfAxis Real.pi
private abbrev halfB : Bool → ℍ[ℝ] := fun i => pulse (halfAxes i) Real.pi
private abbrev axialK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

private abbrev halfSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Slot (fun _ => ℍ[ℝ]) (fun _ => ℝ)

private abbrev halfReadout : Unit → Slot → ℍ[ℝ] → ℝ :=
  fun _ s Z => familyLoss halfA halfB s Z

private def halfActual : Realization halfSignature :=
  realize halfSignature halfReadout (fun e => nomatch e)

private def halfRejected : Realization halfSignature :=
  realize halfSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev halfArena : Arena where
  signature := halfSignature
  Law R :=
    let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let v : Bool → ℍ[ℝ] := fun i =>
      ⟨0, 2 * (1 / Real.sqrt 5), if i then 1 / Real.sqrt 5 else -(1 / Real.sqrt 5), 0⟩
    let A : Bool → ℍ[ℝ] := fun _ => pulse u Real.pi
    let B : Bool → ℍ[ℝ] := fun i => pulse (v i) Real.pi
    let K : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    (∀ i s, ∃ Z, IsAxial Z ∧ IsWorst (B i * A i) (word s (A i) (B i) Z) 0) ∧
      (∀ s Z, IsAxial Z → 36 / 25 ≤ R.readout () s Z) ∧
      IsAxial K ∧ IsFamilyWorst A B .output K (36 / 25)

private theorem half_rejected_fails : ¬ halfArena.Law halfRejected := by
  intro h
  have hK : IsAxial axialK := half_turn_pair_gap.2.2.1
  have bad := h.2.1 .output axialK hK
  change (36 / 25 : ℝ) ≤ 0 at bad
  norm_num at bad

private theorem half_rows (s : Slot) (i : Bool) :
    rows s halfA halfB i =
      (3 / 5, if (match s with | .middle => !i | _ => i) then 4 / 5 else -4 / 5) := by
  let a : ℝ := 1 / Real.sqrt 5
  have ha : a ^ 2 = 1 / 5 := by
    dsimp [a]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hu : normSq halfAxis.im = 1 := by norm_num [halfAxis, normSq_def']
  have hv : normSq (halfAxes i).im = 1 := by
    change normSq (⟨0, 2 * a, if i then a else -a, 0⟩ : ℍ[ℝ]).im = 1
    cases i <;> simp [normSq_def'] <;> nlinarith only [ha]
  have hA : pulse halfAxis Real.pi = halfAxis := by simp [pulse]; rfl
  have hB : pulse (halfAxes i) Real.pi = halfAxes i := by simp [pulse]; rfl
  have proj := (virtualZ_correction hu hv (show halfAxis.imK = 0 from rfl)
    (show (halfAxes i).imK = 0 from rfl) Real.pi Real.pi).2.1 s
  refine Prod.ext ?_ ?_
  · change (slotRelative s (halfA i) (halfB i)).re = 3 / 5
    rw [proj.1, hA, hB]
    change 1 - 2 * axialComm halfAxis
      (⟨0, 2 * a, if i then a else -a, 0⟩ : ℍ[ℝ]) ^ 2 = 3 / 5
    cases i <;> simp [axialComm] <;> linarith only [ha]
  · change (slotRelative s (halfA i) (halfB i)).imK = _
    rw [proj.2.1, hA, hB]
    change 2 * axialComm halfAxis (⟨0, 2 * a, if i then a else -a, 0⟩ : ℍ[ℝ]) *
      slotScalar s halfAxis (⟨0, 2 * a, if i then a else -a, 0⟩ : ℍ[ℝ]) = _
    cases s <;> cases i <;> simp [axialComm, slotScalar, axisDot] <;> nlinarith only [ha]

private theorem half_loss_of_squares (s : Slot) (Z : ℍ[ℝ]) (q : ℝ)
    (h : ∀ i, dot (rows s halfA halfB i) (Z.re, Z.imK) ^ 2 = q) :
    familyLoss halfA halfB s Z = 4 * (1 - q) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dot (rows s halfA halfB i) (Z.re, Z.imK) ^ 2)
  unfold familyLoss score
  rw [hi, h]

private theorem half_dependence : ObservationalDependence halfSignature halfActual := by
  intro _
  refine ⟨.output, 1, axialK, ?_⟩
  change familyLoss halfA halfB .output 1 ≠ familyLoss halfA halfB .output axialK
  have hOne : familyLoss halfA halfB .output 1 = 4 * (1 - 9 / 25) := by
    apply half_loss_of_squares
    intro i
    rw [half_rows]
    cases i <;> norm_num [dot]
  have hK : familyLoss halfA halfB .output axialK = 4 * (1 - 16 / 25) := by
    apply half_loss_of_squares
    intro i
    rw [half_rows]
    cases i <;> norm_num [dot, axialK]
  rw [hOne, hK]
  norm_num

def halfTurnFamily : Registration halfArena (type_of% half_turn_pair_gap) where
  actual := halfActual
  bridge := Iff.rfl
  variation := ⟨half_turn_pair_gap, halfRejected, half_rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    halfArena.Law halfActual halfRejected half_rejected_fails
  dependence := half_dependence

def halfTurnAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    half_turn_pair_gap (Realization halfSignature) Unit Unit where
  unitName := .str ``halfTurnFamily "unit"
  realizationName := ``halfTurnFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfArena⟩
  objectArena := .source ⟨halfArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source halfArena ⟨halfTurnFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize halfSignature halfReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg",
        "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PulseControl.CommonAxialPhaseMinimax
