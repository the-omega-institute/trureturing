import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The carrying gain depends on the outgoing branch and meets its signed facet. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit OctagonReconstruction
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature ℕ (fun _ => Bool) (fun _ => OctagonPlane)

private def actual : Realization sig :=
  realize sig (fun _ d a => link d a) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ d : ℕ, ∀ a : Bool, dot (normal (turn a)) (R.readout () d a) = lambda

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  have h0 := h 1 false
  have hz : dot (normal (turn false)) 0 = lambda := h0
  rw [dot_zero] at hz
  exact (ne_of_gt lambda_pos) hz.symm

private theorem terminal_links_ne : link 1 false ≠ link 1 true := by
  intro heq
  have h₀ := link_contact 1 false
  have h₁ := link_contact 1 true
  rw [← heq] at h₁
  have hcap := spoke_cap 1 (by decide) false false
  rw [spoke_one, norm_neg] at hcap
  have hx := norm_le_iff_signed.mp hcap 0
  norm_num [turn, normal, dot] at h₀ h₁ hx
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hlam : 1 < lambda := by
    unfold lambda
    nlinarith [sqrt_two_sq]
  have hpair : q * ((link 1 false).x - (link 1 false).y) = lambda := by
    linear_combination h₁
  have hdelta : 0 ≤ (link 1 false).x - (link 1 false).y := by
    by_contra! hneg
    have hm := mul_nonpos_of_nonneg_of_nonpos q_nonneg hneg.le
    linarith only [hm, hpair, lambda_pos]
  have hcomp : q * ((link 1 false).x - (link 1 false).y) ≤
      (link 1 false).x - (link 1 false).y := by
    simpa using mul_le_mul_of_nonneg_right q_le_one hdelta
  linarith only [h₀, hx, hpair, hcomp, hlam]

def linkContactFamily : Registration arena (type_of% (@link_contact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨link_contact, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := fun _ => ⟨1, false, true, terminal_links_ne⟩

def linkContactRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@link_contact) (Realization sig) Type Unit where
  unitName := `OctagonReconstruction.link_contact.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles.linkContactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨linkContactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ d a => link d a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem terminal_spokes_ne (b : Bool) : spoke 1 false b ≠ spoke 1 true b := by
  rw [spoke_one, spoke_one]
  intro h
  exact terminal_links_ne (neg_injective h)

private abbrev terminalSignature := signature Bool (fun _ => Bool) (fun _ => OctagonPlane)

private def terminalActual : Realization terminalSignature :=
  realize terminalSignature (fun _ b a => spoke 1 a b) (fun e => nomatch e)

private def terminalRejected : Realization terminalSignature :=
  realize terminalSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev terminalLaw (R : Realization terminalSignature) : Prop :=
  ∀ a b : Bool, R.readout () b a = -link 1 a

private abbrev terminalArena : Arena := ⟨terminalSignature, terminalLaw⟩

private theorem terminalRejected_law : ¬ terminalLaw terminalRejected := by
  intro h
  have hz := congrArg (dot (normal (turn false))) (h false false)
  change dot (normal (turn false)) 0 = dot (normal (turn false)) (-link 1 false) at hz
  rw [dot_zero, dot_neg, link_contact] at hz
  linarith only [hz, lambda_pos]

def terminalSpokeFamily : Registration terminalArena (type_of% (@spoke_one)) where
  actual := terminalActual
  bridge := Iff.rfl
  variation := ⟨spoke_one, terminalRejected, terminalRejected_law⟩
  sensitivity := sensitivity terminalLaw terminalActual terminalRejected terminalRejected_law
  dependence := fun _ => ⟨false, false, true, terminal_spokes_ne false⟩

def terminalSpokeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@spoke_one) (Realization terminalSignature) Type Unit where
  unitName := `OctagonReconstruction.spoke_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles.terminalSpokeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨terminalArena⟩
  objectArena := .source ⟨terminalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source terminalArena ⟨terminalSpokeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize terminalSignature (fun _ b a => spoke 1 a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev spokeSignature :=
  signature (ℕ × Bool) (fun _ => Bool) (fun _ => OctagonPlane)

private def spokeActual : Realization spokeSignature :=
  realize spokeSignature (fun _ p a => spoke p.1 a p.2) (fun e => nomatch e)

private def spokeRejected : Realization spokeSignature :=
  realize spokeSignature (fun _ _ _ => (3 : ℝ) • normal 0) (fun e => nomatch e)

private abbrev spokeLaw (R : Realization spokeSignature) : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d) (a b : Bool), ‖R.readout () (d, b) a‖ ≤ 2

private abbrev spokeArena : Arena := ⟨spokeSignature, spokeLaw⟩

private theorem spokeRejected_law : ¬ spokeLaw spokeRejected := by
  intro h
  have hz := norm_le_iff_signed.mp (h 1 (by decide) false false) 0
  change dot (normal 0) ((3 : ℝ) • normal 0) ≤ 2 at hz
  rw [dot_smul, dot_normal_self, mul_one] at hz
  norm_num at hz

def spokeCapFamily : Registration spokeArena (type_of% (@spoke_cap)) where
  actual := spokeActual
  bridge := Iff.rfl
  variation := ⟨spoke_cap, spokeRejected, spokeRejected_law⟩
  sensitivity := sensitivity spokeLaw spokeActual spokeRejected spokeRejected_law
  dependence := fun _ => ⟨(1, false), false, true, terminal_spokes_ne false⟩

def spokeCapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@spoke_cap) (Realization spokeSignature) Type Unit where
  unitName := `OctagonReconstruction.spoke_cap.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles.spokeCapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spokeArena⟩
  objectArena := .source ⟨spokeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spokeArena ⟨spokeCapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spokeSignature (fun _ p a => spoke p.1 a p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
