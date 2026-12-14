import D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registration for the fixed-table collision and matched rotation classification. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain

noncomputable section

open _root_.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
  (Detector Rotation identity halfTurn)
open _root_.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : List UnitPointer, Σ _ : List UnitPointer, Detector)
    (fun _ => Rotation) (fun _ => List ℝ × List ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p q => fixedReadings p.1 p.2.1 p.2.2 q) (fun e => nomatch e)

private def extraReading : Realization signature :=
  realize signature (fun _ _ _ => ([0], [])) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (g : ℝ), 0 < g → ∀ (ref out : List UnitPointer), ref.length + out.length ≤ 4 →
    ∃ dMinus dPlus : Detector, ∃ qMinus qPlus : Rotation, detectorGainSq dMinus = g ^ 2 ∧
      detectorGainSq dPlus = g ^ 2 ∧ qMinus.c = -qPlus.c ∧ qMinus.s = -qPlus.s ∧
      R.readout () ⟨ref, out, dMinus⟩ qMinus = fixedReadings ref out dPlus qPlus

private theorem extra_reading_fails : ¬ arena.Law extraReading := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h 1 one_pos [] [] (by decide)
  have hlen := congrArg (fun p : List ℝ × List ℝ => p.1.length) he
  change (1 : ℕ) = 0 at hlen
  exact Nat.one_ne_zero hlen

private theorem actual_varies : ObservationalDependence signature actual := by
  intro _
  let u : UnitPointer := ⟨(1, 0), by norm_num⟩
  refine ⟨⟨[], [u], ⟨0, 1, 0⟩⟩, identity, halfTurn, ?_⟩
  intro he
  have h := congrArg Prod.snd he
  change [(0 : ℝ) + ((1 * 1 + 0 * 0) * 1 + (0 * 1 - 1 * 0) * 0)] =
    [0 + ((1 * (-1) + 0 * 0) * 1 + (0 * (-1) - 1 * 0) * 0)] at h
  norm_num at h

def collisionEvidence : Registration arena (type_of% four_shot_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_shot_collision, extraReading, extra_reading_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual extraReading extra_reading_fails
  dependence := actual_varies

def collisionAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    four_shot_collision (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain.collisionUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain.collisionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨collisionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => fixedReadings p.1 p.2.1 p.2.2 q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
    definition := none
    coordinates := #[2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev matchedSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Rotation) (fun _ => ℝ)

private def matchedActual : Realization matchedSignature :=
  realize matchedSignature (fun _ _ q => q.c) (fun e => nomatch e)

private def constantCosine : Realization matchedSignature :=
  realize matchedSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def matchedLaw (R : Realization matchedSignature) : Prop :=
  ∀ (g : ℝ), 0 < g → ∀ (A B : ℝ × ℝ),
    let w := (A.1 - B.1, A.2 - B.2)
    let m := ((A.1 + B.1) / 2, (A.2 + B.2) / 2)
    let C := g ^ 2 - (w.1 ^ 2 + w.2 ^ 2) / 4
    let c := 1 - (w.1 ^ 2 + w.2 ^ 2) / (2 * g ^ 2)
    let z₀ := (m.1 * w.1 + m.2 * w.2) / (w.1 + w.2)
    let s₀ := ((m.1 - z₀) * w.2 - (m.2 - z₀) * w.1) / g ^ 2
    let s := Real.sqrt (C / 2) * (w.2 - w.1) / g ^ 2
    (w = (0, 0) →
      ((∃ q, MatchedFits g A B q) ↔ (A.1 - A.2) ^ 2 ≤ 2 * g ^ 2) ∧
      ∀ q, MatchedFits g A B q ↔ (A.1 - A.2) ^ 2 ≤ 2 * g ^ 2 ∧ q = identity) ∧
    (w.1 + w.2 ≠ 0 →
      ((∃ q, MatchedFits g A B q) ↔ (m.1 - z₀) ^ 2 + (m.2 - z₀) ^ 2 = C) ∧
      ∀ q, MatchedFits g A B q ↔
        (m.1 - z₀) ^ 2 + (m.2 - z₀) ^ 2 = C ∧ R.readout () () q = c ∧ q.s = s₀) ∧
    (w ≠ (0, 0) → w.1 + w.2 = 0 →
      ((∃ q, MatchedFits g A B q) ↔ m.1 * w.1 + m.2 * w.2 = 0 ∧ 0 ≤ C) ∧
      (∀ q, MatchedFits g A B q ↔
        m.1 * w.1 + m.2 * w.2 = 0 ∧ 0 ≤ C ∧ q.c = c ∧ (q.s = s ∨ q.s = -s)) ∧
      (m.1 * w.1 + m.2 * w.2 = 0 → 0 ≤ C →
        ∃ p r, MatchedFits g A B p ∧ MatchedFits g A B r ∧
          p.c = r.c ∧ p.s = -r.s ∧ (p = r ↔ C = 0) ∧ (p = halfTurn ↔ C = 0)))

private abbrev matchedArena : Arena := ⟨matchedSignature, matchedLaw⟩

private theorem constant_cosine_fails : ¬ matchedArena.Law constantCosine := by
  intro h
  have fit : MatchedFits 1 (1, 0) (-1, 0) halfTurn := by
    refine ⟨⟨0, 1, 0⟩, ?_, ?_, ?_⟩
    · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
      norm_num
    · exact Prod.ext (by norm_num) (by norm_num)
    · apply Prod.ext
      · change (-1 : ℝ) = 0 + (1 * (-1) + 0 * 0)
        norm_num
      · change (0 : ℝ) = 0 + (0 * (-1) - 1 * 0)
        norm_num
  have hh := h 1 one_pos (1, 0) (-1, 0)
  have hc := (((hh.2.1 (by norm_num)).2 halfTurn).mp fit).2.1
  change (1 : ℝ) = 1 - (((1 - (-1)) ^ 2 + (0 - 0) ^ 2) / (2 * 1 ^ 2)) at hc
  norm_num at hc

def matchedEvidence : Registration matchedArena (type_of% matched_fit_iff) where
  actual := matchedActual
  bridge := Iff.rfl
  variation := ⟨matched_fit_iff, constantCosine, constant_cosine_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    matchedArena.Law matchedActual constantCosine constant_cosine_fails
  dependence := by
    intro _
    exact ⟨(), identity, halfTurn, by change (1 : ℝ) ≠ -1; norm_num⟩

def matchedAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    matched_fit_iff (Realization matchedSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain.matchedUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain.matchedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨matchedArena⟩
  objectArena := .source ⟨matchedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matchedArena ⟨matchedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matchedSignature (fun _ _ q => q.c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body",
        "arg","fn","arg","body","arg","body","arg","arg","fn","arg","fn","arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
