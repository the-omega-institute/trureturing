import D5.S3.Analysis.AffineOdeSeparation
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Reg.Support.UniverseSingleReadout

/-! Registration of the vanishing-sum observation on the ray. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Reg.D5.S3.Analysis.AffineOdeSeparation

open _root_.D5.S3.Analysis.AffineOdeSeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ → Prop) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ a f => ∀ t ∈ Ioi a, f t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (a : ℝ) (parameter : Fin n → 𝕜), Function.Injective parameter →
    ∀ (B p : ℝ → 𝕜), (∀ t ∈ Ioi a, B t ≠ 0) → (∀ t ∈ Ioi a, p t ≠ 0) →
    ∀ (coef : Fin (r + 1) → ℝ → 𝕜)
    (jet : Fin n → Fin (r + 1) → ℝ → 𝕜) (weightedDeriv : Fin n → ℝ → 𝕜),
    (∀ i (j : Fin r) t, t ∈ Ioi a → HasDerivAt (jet i j.castSucc) (jet i j.succ t) t) →
    (∀ i t, t ∈ Ioi a → HasDerivAt (fun t => B t * jet i 0 t) (weightedDeriv i t) t) →
    (∀ i t, t ∈ Ioi a →
      (∑ j, coef j t * jet i j t) + parameter i * p t * weightedDeriv i t = 0) →
    (∀ i, Tendsto (fun t => B t * jet i 0 t) atTop (𝓝 0)) →
    R.readout () a (fun t => ∑ i, jet i 0 t = 0) →
    ∀ i t, t ∈ Ioi a → jet i 0 t = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let jets : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ t => Real.exp (-t)
  have bad := @law ℝ inferInstance 1 0 0 (fun _ => 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => 1) (fun _ => 1) (fun _ _ => one_ne_zero) (fun _ _ => one_ne_zero)
    (fun _ _ => 1) jets (fun _ t => -Real.exp (-t))
    (fun _ j => Fin.elim0 j) (fun _ t _ => by
      simpa [jets, Function.comp_def] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    (fun _ t _ => by simp [jets])
    (fun _ => by simpa only [jets, one_mul, Function.comp_def] using
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    trivial 0 1 (by norm_num [mem_Ioi])
  exact (Real.exp_pos (-1)).ne' bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (fun _ => True), (fun _ => False), ?_⟩
  intro eq
  change (∀ t ∈ Ioi (0 : ℝ), True) = (∀ t ∈ Ioi (0 : ℝ), False) at eq
  have h : ∀ t ∈ Ioi (0 : ℝ), False := eq.mp (fun _ _ => trivial)
  exact h 1 (by norm_num [mem_Ioi])

def source : Registration arena (type_of% @separate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separate, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@separate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.AffineOdeSeparation.separate.__information_unit
  realizationName := `Reg.D5.S3.Analysis.AffineOdeSeparation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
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

end Reg.D5.S3.Analysis.AffineOdeSeparation
