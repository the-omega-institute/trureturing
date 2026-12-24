import D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount

open Matrix
open _root_.D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev momentArena : Arena where
  signature := signature
  Law R := ∀ {n N : ℕ} (w : Fin N → ℝ), (∀ i, 0 < w i) →
    ∀ (v : Fin N → Fin n → ℝ), (∃ i, v i ≠ 0) → ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ x, ∑ i, w i * (v i ⬝ᵥ x) ^ 4 = (x ⬝ᵥ x) * (x ⬝ᵥ B *ᵥ x)) →
        (n - 1) * (n + 2) ≤ 2 * R.readout () () N

private theorem moment_rejected : ¬ momentArena.Law zero := by
  intro h
  have := h (n := 2) (N := 4) ![4, 4, 1, 1] (by intro i; fin_cases i <;> simp)
    ![![1, 0], ![0, 1], ![1, 1], ![1, -1]] ⟨0, fun e => one_ne_zero (congrFun e 0)⟩
    ((6 : ℝ) • 1) (by
      intro x
      simp [Fin.sum_univ_four, smul_mulVec, dotProduct, Fin.sum_univ_two]
      ring)
  exact Nat.not_succ_le_zero 3 this

def momentFamily : Registration momentArena (type_of% @quartic_moment_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quartic_moment_card, zero, moment_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ moment_rejected
  dependence := depends

def momentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_moment_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount.quartic_moment_card.__information_unit
  realizationName := `Reg.D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount.momentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨momentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev erasureArena : Arena where
  signature := signature
  Law R := (∀ N : ℕ, 0 < N → ∀ w : Fin N → ℝ, (∀ i, 0 < w i) →
      ∀ R' : Fin N → orthogonalGroup (Fin 3) ℝ,
        (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
          ∑ i, w i • ((R' i).1 * Q * (R' i).1ᵀ) = 0) → 9 ≤ R.readout () () N) ∧
    ∃ R' : Fin 9 → specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
        ∑ i, (R' i).1 * Q * (R' i).1ᵀ = 0

private theorem erasure_rejected : ¬ erasureArena.Law zero := by
  rintro ⟨h, R, hR⟩
  have := h 9 (by norm_num) (fun _ => 1) (fun _ => one_pos)
    (fun i => ⟨(R i).1, (mem_specialOrthogonalGroup_iff.mp (R i).2).1⟩)
    (fun Q hQ ht => by simpa only [one_smul] using hR Q hQ ht)
  exact Nat.not_succ_le_zero 8 this

def erasureFamily : Registration erasureArena (type_of% @nine_least_quadrupole_erasure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nine_least_quadrupole_erasure, zero, erasure_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ erasure_rejected
  dependence := depends

def erasureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nine_least_quadrupole_erasure) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount.nine_least_quadrupole_erasure.__information_unit
  realizationName := `Reg.D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount.erasureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨erasureArena⟩
  objectArena := .source ⟨erasureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source erasureArena ⟨erasureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
