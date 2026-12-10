import D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the doubled-phase band-edge cosine. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralProbabilityMinimax
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.cos (2*x)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def probabilityLaw (R : Realization signature) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w v : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, |v i| ≤ 1) →
    let D := fun x : ℝ => 1 - R.readout () () x
    let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
      (∑ i, w i * Real.sin (x*v i))^2)
    (∀ x, L x = ∑ i, ∑ j, w i * w j * (1 - Real.cos (x*(v i - v j)))) ∧
    (∀ x, 0 ≤ x → x ≤ Real.pi/2 → 0 ≤ L x ∧ L x ≤ D x/2) ∧
    (∀ s t, 0 < s → s ≤ t → t ≤ Real.pi/2 → L s * D t ≤ L t * D s) ∧
    (∀ k : ℝ, 0 ≤ k → k ≤ 1/2 →
      ∃ wEdge vEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧ (∑ i, wEdge i = 1) ∧
        (∀ i, |vEdge i| ≤ 1) ∧
        (∀ x : ℝ, 1 - ((∑ i, wEdge i * Real.cos (x*vEdge i))^2 +
          (∑ i, wEdge i * Real.sin (x*vEdge i))^2) = k * D x)) ∧
    (∀ (A : ℝ → ℝ) (s t k e : ℝ),
      0 < s → s ≤ t → t ≤ Real.pi/2 → 0 ≤ k → k ≤ 1/2 → 0 ≤ e →
      A s - k * D s = e → A t - k * D t = -e →
      e ≤ max |L s - A s| |L t - A t| ∧
        max |k * D s - A s| |k * D t - A t| = e)

private abbrev arena : Arena := ⟨signature, probabilityLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  let w : ULift.{u} (Fin 2) → ℝ := fun _ => 1/2
  let v : ULift.{u} (Fin 2) → ℝ := fun i => if i.down = 0 then -1 else 1
  have hw : ∀ i, 0 ≤ w i := by intro; norm_num [w]
  let lift : Fin 2 ≃ ULift.{u} (Fin 2) := Equiv.ulift.symm
  have hsum : ∑ i, w i = 1 := by
    rw [← lift.sum_comp w]
    norm_num [w, Fin.sum_univ_two]
  have hv : ∀ i, |v i| ≤ 1 := by intro i; dsimp [v]; split_ifs <;> norm_num
  have cap := ((law w v hw hsum hv).2.1 (Real.pi/2)
    (by linarith [Real.pi_pos]) le_rfl).2
  have hc : (∑ i, w i * Real.cos ((Real.pi/2)*v i)) = 0 := by
    rw [← lift.sum_comp (fun i => w i * Real.cos ((Real.pi/2)*v i))]
    norm_num [lift, w, v, Fin.sum_univ_two, Real.cos_neg]
  have hs : (∑ i, w i * Real.sin ((Real.pi/2)*v i)) = 0 := by
    rw [← lift.sum_comp (fun i => w i * Real.sin ((Real.pi/2)*v i))]
    norm_num [lift, w, v, Fin.sum_univ_two, Real.sin_neg]
  change 1 - ((∑ i, w i * Real.cos ((Real.pi/2)*v i))^2 +
    (∑ i, w i * Real.sin ((Real.pi/2)*v i))^2) ≤ (1-1)/2 at cap
  rw [hc, hs] at cap
  norm_num at cap

def source : Registration arena.{u} (type_of% @spectral_probability_minimax.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_probability_minimax.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi/2, ?_⟩
    change Real.cos (2*0) ≠ Real.cos (2*(Real.pi/2))
    rw [show 2*(Real.pi/2)=Real.pi by ring]
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_probability_minimax.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralProbabilityMinimax.spectral_probability_minimax.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.cos (2*x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value",
        "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
