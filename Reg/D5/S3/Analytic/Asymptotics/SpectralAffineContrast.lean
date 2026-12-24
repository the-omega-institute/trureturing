import D5.S3.Analytic.Asymptotics.SpectralAffineContrast
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the doubled-phase loss scale in the affine contrast. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralAffineContrast
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralAffineContrast

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.cos (2*x)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def contrastLaw (R : Realization signature) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w v : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, |v i| ≤ 1) →
    ∀ (s t a bC bM gainC gainM : ℝ),
    0 < s → s < t → t ≤ Real.pi / 2 → 0 < a →
    (1 - Real.cos (2*s))/(1 - Real.cos (2*t)) < s/t →
    0 ≤ gainC → 0 < gainM →
    let D := fun x : ℝ => 1 - R.readout () () x
    let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
      (∑ i, w i * Real.sin (x*v i))^2)
    let A := fun x : ℝ => 1 - Real.exp (-a*x)
    let c := D s / D t
    let r := s/t
    let fC := fun x : ℝ => bC + gainC * L x
    let fM := fun x : ℝ => bM + gainM * A x
    let contrast := fun (f : ℝ → ℝ) (ρ : ℝ) =>
      f s - ρ * f t - (1-ρ) * f 0
    let G := gainM * (A s - c * A t)
    (0 < gainM * (r-c) * A t ∧ gainM * (r-c) * A t ≤ G) ∧
    (∀ ρ, c ≤ ρ → ρ < r → contrast fC ρ ≤ 0 ∧
      gainM * (r-ρ) * A t ≤ contrast fM ρ ∧ 0 < contrast fM ρ) ∧
    (∀ ε : ℝ, |fM 0-fC 0| ≤ ε → |fM s-fC s| ≤ ε →
      |fM t-fC t| ≤ ε → G ≤ 2*ε) ∧
    (0 < gainC → gainM * A t ≤ gainC * D t / 2 →
      ∃ wEdge vEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧
        (∑ i, wEdge i = 1) ∧ (∀ i, |vEdge i| ≤ 1) ∧
        let bEdge := bM + G/2
        let fEdge := fun x : ℝ => bEdge + gainC *
          (1 - ((∑ i, wEdge i * Real.cos (x*vEdge i))^2 +
            (∑ i, wEdge i * Real.sin (x*vEdge i))^2))
        fM 0-fEdge 0 = -(G/2) ∧ fM s-fEdge s = G/2 ∧
        fM t-fEdge t = -(G/2) ∧
        (0 ≤ bEdge → bEdge + gainC ≤ 1 →
          ∀ x, 0 ≤ fEdge x ∧ fEdge x ≤ 1))

private abbrev arena : Arena := ⟨signature, contrastLaw.{u}⟩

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
  have hr : (Real.pi/6)/(Real.pi/3) = 1/2 := by
    field_simp [Real.pi_ne_zero] <;> norm_num
  have hshape : (1 - Real.cos (2*(Real.pi/6))) /
      (1 - Real.cos (2*(Real.pi/3))) < (Real.pi/6)/(Real.pi/3) := by
    rw [show 2*(Real.pi/6)=Real.pi/3 by ring,
      show 2*(Real.pi/3)=Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three, hr]
    norm_num
  have bad := ((law w v hw hsum hv (Real.pi/6) (Real.pi/3) 1 0 0 1 1
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by norm_num) hshape (by norm_num) (by norm_num)).2.1
    0 (by simp [erased, realize]) (by rw [hr]; norm_num)).1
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

def source : Registration arena.{u} (type_of% @spectral_affine_contrast.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_affine_contrast.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi/2, ?_⟩
    change Real.cos (2*0) ≠ Real.cos (2*(Real.pi/2))
    rw [show 2*(Real.pi/2)=Real.pi by ring]
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_affine_contrast.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralAffineContrast.spectral_affine_contrast.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralAffineContrast.source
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
    owner := `D5.S3.Analytic.Asymptotics.SpectralAffineContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value", "body", "arg"]
      stateBinder := 21
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralAffineContrast
