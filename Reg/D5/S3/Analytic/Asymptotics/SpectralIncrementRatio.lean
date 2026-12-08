import D5.S3.Analytic.Asymptotics.SpectralIncrementRatio
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the doubled-phase scale in the probability increment ratio. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralIncrementRatio
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralIncrementRatio

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.cos (2*x)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def incrementLaw (R : Realization signature) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w v : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, |v i| ≤ 1) →
    (∀ u s t : ℝ, 0 ≤ u → u < s → s < t → t ≤ Real.pi →
      let D := fun x : ℝ => 1 - Real.cos x
      let L := fun x : ℝ => ∑ i, w i * (1 - Real.cos (x*v i))
      (L s - L u)*(D t - D s) ≤ (L t - L s)*(D s - D u)) ∧
    ((∑ i, w i = 1) → ∀ u s t : ℝ, 0 ≤ u → u < s → s < t → t ≤ Real.pi/2 →
      let D := fun x : ℝ => 1 - R.readout () () x
      let P := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
        (∑ i, w i * Real.sin (x*v i))^2)
      let c := (D s - D u)/(D t - D u)
      let r := (s-u)/(t-u)
      (P s - P u)*(D t - D s) ≤ (P t - P s)*(D s - D u) ∧
      ∀ a bC bM gainC gainM ρ : ℝ, 0 < a → 0 ≤ gainC → 0 < gainM →
        c ≤ ρ → ρ ≤ r →
        let A := fun x : ℝ => 1 - Real.exp (-a*x)
        let fC := fun x : ℝ => bC + gainC * P x
        let fM := fun x : ℝ => bM + gainM * A x
        let contrast := fun f : ℝ → ℝ => f s - ρ*f t - (1-ρ)*f u
        contrast fC ≤ 0 ∧ 0 < contrast fM)

private abbrev arena : Arena := ⟨signature, incrementLaw.{u}⟩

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
  have bad := (((law w v hw hv).2 hsum 0 (Real.pi/6) (Real.pi/3)
    (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).2 1 0 0 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by simp [erased, realize]) (by
      change 0 ≤ (Real.pi/6 - 0) / (Real.pi/3 - 0)
      rw [sub_zero, sub_zero]
      positivity)).1
  have hc : (∑ i, w i * Real.cos ((Real.pi/6)*v i)) = Real.cos (Real.pi/6) := by
    rw [← lift.sum_comp (fun i => w i * Real.cos ((Real.pi/6)*v i))]
    simp [lift, w, v, Fin.sum_univ_two, Real.cos_neg]
    ring
  have hs : (∑ i, w i * Real.sin ((Real.pi/6)*v i)) = 0 := by
    rw [← lift.sum_comp (fun i => w i * Real.sin ((Real.pi/6)*v i))]
    simp [lift, w, v, Fin.sum_univ_two, Real.sin_neg]
  simp [hsum, hc, hs] at bad
  have hsqrt : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [abs_of_nonneg hsqrt] at bad
  have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

def source : Registration arena.{u} (type_of% @spectral_increment_ratio.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_increment_ratio.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi/2, ?_⟩
    change Real.cos (2*0) ≠ Real.cos (2*(Real.pi/2))
    rw [show 2*(Real.pi/2)=Real.pi by ring]
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_increment_ratio.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralIncrementRatio.spectral_increment_ratio.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralIncrementRatio.source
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
    owner := `D5.S3.Analytic.Asymptotics.SpectralIncrementRatio
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "value", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralIncrementRatio
