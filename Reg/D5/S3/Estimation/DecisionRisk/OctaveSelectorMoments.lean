import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments

open _root_.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev sig : Signature where
  Params := Unit
  State _ := Selector
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e)

/-- The uncalibrated observer reads the second-degree channel a second time. -/
def repeated : Realization sig := realize sig (fun _ _ t => moment 2 t) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ q z : ℝ,
    (∃ t : Selector, Admissible t ∧ moment 0 t = 1/4 ∧ moment 2 t = 7/24*q ∧
      R.readout () () t = 31/160*z) ↔
    19/56 ≤ q ∧ q ≤ 37/56 ∧ lower q ≤ z ∧ z ≤ 1-lower (1-q)

private theorem repeated_fails : ¬ arena.Law repeated := by
  intro h
  obtain ⟨t,_,_,sq,quart⟩ := (h (1/2) (1/2)).mpr (by norm_num [lower])
  change moment 2 t = _ at quart
  linarith

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  obtain ⟨l,_,_,_,hl⟩ := (octave_selector_moments (1/2) (lower (1/2))).mpr (by norm_num [lower])
  obtain ⟨h,_,_,_,hh⟩ := (octave_selector_moments (1/2) (1-lower (1/2))).mpr (by norm_num [lower])
  refine ⟨(),l,h,?_⟩
  change moment 4 l ≠ moment 4 h
  rw [hl,hh]
  norm_num [lower]

def evidence : Registration arena (type_of% (@octave_selector_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@octave_selector_moments,repeated,repeated_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨repeated,?_,rfl,repeated_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def octaveRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octave_selector_moments) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.octave_selector_moments.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","arg","body","arg","arg","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms octaveRegistration

-- For r=10 and η=29/100 the required normalized offsets are −5/101 and −3030/31003.
private def sampleQ (m : ℝ) := m+(-5/101)/maxWidth (29/100) m
private def sampleZ (m : ℝ) := m+(-3030/31003)/maxWidth (29/100) m

private theorem positive_sample :
    MomentRegion (7/12) (sampleQ (7/12)) (sampleZ (7/12)) := by
  norm_num [MomentRegion,qLow,qHigh,quarticFloor,centerSq,maxWidth,sampleQ,sampleZ,max_def]

private theorem exact_decoders :
    (¬ ∃ t : Selector, Admissible t ∧
      channelRead (29/100) 0 1 (2*moment 0 t)=1/2 ∧
      channelRead (29/100) 0 1 (24/7*moment 2 t)=1/2-5/101 ∧
      channelRead (29/100) 0 1 (160/31*moment 4 t)=1/2-3030/31003) ∧
    (∃ t : Selector, Admissible t ∧
      channelRead (29/100) 0 (100/107) (2*moment 0 t)=1/2 ∧
      channelRead (29/100) 0 (100/107) (24/7*moment 2 t)=1/2-5/101 ∧
      channelRead (29/100) 0 (100/107) (160/31*moment 4 t)=1/2-3030/31003) := by
  constructor
  · rintro ⟨t,ht,h₀,h₂,h₄⟩
    have h := (octave_selector_variable_moments (m := 1/2) ⟨by norm_num,by norm_num⟩
      (sampleQ (1/2)) (sampleZ (1/2))).mp
      ⟨t,ht,by unfold channelRead at h₀; linarith,
        by norm_num [sampleQ,maxWidth,max_def,channelRead] at *; linarith,
        by norm_num [sampleZ,maxWidth,max_def,channelRead] at *; linarith⟩
    norm_num [MomentRegion,qLow,qHigh,quarticFloor,centerSq,maxWidth,sampleQ,sampleZ,max_def] at h
  · obtain ⟨t,ht,h₀,h₂,h₄⟩ := (octave_selector_variable_moments (m := 7/12) ⟨by norm_num,by norm_num⟩ _ _).mpr positive_sample
    refine ⟨t,ht,?_,?_,?_⟩
    · rw [h₀]; norm_num [channelRead]
    · rw [h₂]; norm_num [channelRead,sampleQ,maxWidth,max_def]
    · rw [h₄]; norm_num [channelRead,sampleZ,maxWidth,max_def]

abbrev massArena : Arena where
  signature := sig
  Law R := ∀ {m : ℝ}, m ∈ Set.Ioo 0 1 → ∀ q z : ℝ,
    (∃ t : Selector, Admissible t ∧ moment 0 t=m/2 ∧ moment 2 t=7/24*q ∧
      R.readout () () t=31/160*z) ↔ MomentRegion m q z

private theorem massRepeatedFails : ¬ massArena.Law repeated := by
  intro h
  obtain ⟨t,_,_,sq,quart⟩ := (h (m := 1/2) ⟨by norm_num,by norm_num⟩ (1/2) (1/2)).mpr
    (by norm_num [MomentRegion,qLow,qHigh,quarticFloor,centerSq])
  change moment 2 t = _ at quart
  linarith
def evidenceMass : Registration massArena (type_of% (@octave_selector_variable_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@octave_selector_variable_moments,repeated,massRepeatedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨repeated,?_,rfl,massRepeatedFails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registrationMass : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octave_selector_variable_moments) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.octave_selector_variable_moments.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.evidenceMass
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨evidenceMass⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","body","arg","arg","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev channelArena : Arena where
  signature := sig
  Law R := ∀ (η x y : ℝ) (_ : 0 ≤ η ∧ η < 1/2),
    (∃ (t : Selector) (p₀ p₁ : ℝ), Admissible t ∧ 0≤p₀ ∧ p₀≤p₁ ∧ p₁≤1 ∧
      channelRead η p₀ p₁ (2*moment 0 t)=1/2 ∧
      channelRead η p₀ p₁ (24/7*moment 2 t)=1/2+x ∧
      channelRead η p₀ p₁ (160/31*R.readout () () t)=1/2+y) ↔
    ∃ m ∈ Set.Ioo (0:ℝ) 1, MomentRegion m (m+x/maxWidth η m) (m+y/maxWidth η m)

def duplicatedChannel : Realization sig :=
  realize sig (fun _ _ t => (31/160)*(24/7*moment 2 t)) (fun e => nomatch e)

private theorem channelDuplicatedFails : ¬ channelArena.Law duplicatedChannel := by
  intro h
  -- A height bit can move the quartic readout while the quadratic offset stays zero.
  have centered : MomentRegion (1/2) (1/2+0/maxWidth (29/100) (1/2))
      (1/2+(21/5000)/maxWidth (29/100) (1/2)) := by
    norm_num [MomentRegion,qLow,qHigh,quarticFloor,centerSq,maxWidth,max_def]
  obtain ⟨t,p₀,p₁,_,_,_,_,_,hq,hz⟩ := (h (29/100) 0 (21/5000)
    ⟨by norm_num,by norm_num⟩).mpr ⟨1/2,⟨by norm_num,by norm_num⟩,centered⟩
  change channelRead _ _ _ (160/31*((31/160)*(24/7*moment 2 t))) = _ at hz
  have same : (160/31:ℝ)*((31/160)*(24/7*moment 2 t))=24/7*moment 2 t := by ring
  rw [same,hq] at hz
  norm_num at hz
def evidenceChannel : Registration channelArena (type_of% (@noisy_octave_decoder)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@noisy_octave_decoder,duplicatedChannel,channelDuplicatedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨duplicatedChannel,?_,rfl,channelDuplicatedFails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registrationChannel : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@noisy_octave_decoder) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.noisy_octave_decoder.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.evidenceChannel
  realizationSource := none
  generated := false
  arena := .source ⟨channelArena⟩
  objectArena := .source ⟨channelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source channelArena ⟨evidenceChannel⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","body","arg","body","arg","body","arg","arg","arg","arg","arg","arg","fn","arg","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
