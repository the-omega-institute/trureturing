import D5.S3.Analysis.FutureDuhamel
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Reg.Support.UniverseSingleReadout

/-! Registration of the forced oscillator using its displacement as the readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open _root_.D5.S3.Analysis.FutureDuhamel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analysis.FutureDuhamel

universe u

noncomputable section

private structure Input where
  E : Type u
  [normed : NormedAddCommGroup E]
  [realSpace : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  frequency : ℝ

attribute [instance] Input.normed Input.realSpace Input.complete

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Input.{u} (fun p => ℝ → p.E)
    (fun p => ℝ → p.E)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p F => displacement p.frequency F) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (k : ℝ), k ≠ 0 → ∀ (F : ℝ → E), Integrable F →
      ∀ {t : ℝ}, ContinuousAt F t →
        HasDerivAt (R.readout () ⟨E, k⟩ F) (velocity k F t) t ∧
          HasDerivAt (velocity k F) (F t - k ^ 2 • R.readout () ⟨E, k⟩ F t) t

private abbrev Sample := EuclideanSpace ℝ (ULift.{u} Unit)
private def direction : Sample.{u} := EuclideanSpace.single ⟨()⟩ 1
private def force (t : ℝ) : Sample.{u} := max 0 (1 - |t|) • direction
private theorem force_continuous : Continuous (force : ℝ → Sample.{u}) := by
  unfold force
  fun_prop

private theorem force_integrable : Integrable (force : ℝ → Sample.{u}) := by
  apply force_continuous.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro t ht
  by_contra h
  rw [Set.mem_Icc, not_and_or] at h
  have ha : 1 ≤ |t| := by
    rcases h with h | h
    · exact (le_abs.mpr (Or.inr (by linarith)))
    · exact (le_abs.mpr (Or.inl (le_of_lt (lt_of_not_ge h))))
  have hz : force t = (0 : Sample.{u}) := by simp [force, max_eq_left (sub_nonpos.mpr ha)]
  exact ht hz

private theorem force_nonzero : force 0 ≠ (0 : Sample.{u}) := by
  intro hz
  have hz' := congrArg (fun x : Sample.{u} => x ⟨()⟩) hz
  simp [force, direction] at hz'

private theorem contradictions (law : ∀ t : ℝ,
    HasDerivAt (0 : ℝ → Sample.{u}) (velocity 1 (force : ℝ → Sample.{u}) t) t ∧
      HasDerivAt (velocity 1 (force : ℝ → Sample.{u})) ((force : ℝ → Sample.{u}) t) t) : False := by
  have hvel : velocity 1 (force : ℝ → Sample.{u}) = 0 := by
    funext t
    exact (law t).1.unique (hasDerivAt_const t (0 : Sample.{u}))
  have hd := (law 0).2
  change HasDerivAt (velocity 1 (force : ℝ → Sample.{u})) ((force : ℝ → Sample.{u}) 0) 0 at hd
  rw [hvel] at hd
  exact force_nonzero.{u} (hd.unique (hasDerivAt_const 0 (0 : Sample.{u})))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  apply contradictions.{u}
  intro t
  have ht := h 1 one_ne_zero (force : ℝ → Sample.{u}) force_integrable
    (t := t) force_continuous.continuousAt
  refine ⟨ht.1, ?_⟩
  convert ht.2 using 1
  change force t = force t - (1 : ℝ) ^ 2 • (0 : Sample.{u})
  simp

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Sample.{u}, 1⟩, force, 0, ?_⟩
  change displacement 1 (force : ℝ → Sample.{u}) ≠ displacement 1 (0 : ℝ → Sample.{u})
  intro h
  have hz : displacement 1 (0 : ℝ → Sample.{u}) = 0 := by
    funext t
    simp [displacement]
  rw [hz] at h
  apply contradictions.{u}
  intro t
  have ht := oscillator 1 one_ne_zero (force : ℝ → Sample.{u}) force_integrable
    (t := t) force_continuous.continuousAt
  simpa [h] using ht

def source : Registration arena.{u} (type_of% @oscillator.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oscillator.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oscillator.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Analysis.FutureDuhamel.oscillator.__information_unit
  realizationName := `Reg.D5.S3.Analysis.FutureDuhamel.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.FutureDuhamel
