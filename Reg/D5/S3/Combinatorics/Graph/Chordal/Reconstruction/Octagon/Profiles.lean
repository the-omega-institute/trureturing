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

private theorem depends_on_branch : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, false, true, ?_⟩
  change link 1 false ≠ link 1 true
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
  dependence := depends_on_branch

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

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
