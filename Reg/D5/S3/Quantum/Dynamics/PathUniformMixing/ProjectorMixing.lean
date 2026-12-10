import D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound normalization and spectral readouts for the path mixing implications. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev normalization : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization normalization :=
  realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e)

private def rejected : Realization normalization :=
  realize normalization (fun _ _ _ => -1) (fun e => nomatch e)

private theorem normalization_depends (R : Unit) :
    ∃ n : Unit, ∃ x y : ℝ, actual.readout R n x ≠ actual.readout R n y := by
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℝ) / 1 ≠ 1 / 2
  norm_num

private abbrev fullArena : Arena where
  signature := normalization
  Law R := ∀ {N k : ℕ} (t w : Fin k → ℝ),
    (∀ r s : Fin N, (∑ j, w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) =
      targetMoment r s) →
    ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = R.readout () () (N : ℝ)

private theorem fullRejected_fails : ¬ fullArena.Law rejected := by
  intro h
  have hv := h (N := 1) (k := 1) (fun _ => 0) (fun _ => 1) (by
    intro r s
    have hrs : r = s := Subsingleton.elim _ _
    simp [hrs, targetMoment]) 0 0
  change (∑ j : Fin 1, (1 : ℝ) * mixingMatrix 1 0 0 0) = -1 at hv
  have hn : 0 ≤ ∑ j : Fin 1, (1 : ℝ) * mixingMatrix 1 0 0 0 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Complex.normSq_nonneg _)
  linarith

private def firstIndex : PathIndex 3 := ⟨1, by decide⟩

private theorem frequency_three : frequency 3 firstIndex = -1 := by
  unfold frequency
  norm_num only [firstIndex, Nat.cast_ofNat]
  rw [show 2 * Real.pi * (1 : ℝ) / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private theorem singleton_diff (i j : PathIndex 3) :
    (∑ _ : Fin 1, (1 : ℝ) * Real.cos ((frequency 3 i - frequency 3 j) * (Real.pi / 4))) =
      if i = j then 1 else -(1 / (2 : ℝ)) := by
  have hi : i = firstIndex := by
    apply Subtype.ext
    have := Finset.mem_Icc.mp i.property
    change i.val = 1
    omega
  have hj : j = firstIndex := by
    apply Subtype.ext
    have := Finset.mem_Icc.mp j.property
    change j.val = 1
    omega
  simp [hi, hj]

private theorem singleton_sum (i j : PathIndex 3) :
    (∑ _ : Fin 1, (1 : ℝ) * Real.cos ((frequency 3 i + frequency 3 j) * (Real.pi / 4))) = 0 := by
  have hfreq (k : PathIndex 3) : frequency 3 k = -1 := by
    have hk : k = firstIndex := by
      apply Subtype.ext
      have := Finset.mem_Icc.mp k.property
      change k.val = 1
      omega
    rw [hk, frequency_three]
  simp only [hfreq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, one_mul]
  rw [show ((-1 : ℝ) + -1) * (Real.pi / 4) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_pi_div_two]

private abbrev halfArena : Arena where
  signature := normalization
  Law R := ∀ {N : ℕ}, Even N → ∀ {k : ℕ} (t w : Fin k → ℝ),
    (∀ i j : PathIndex (N + 1),
      (∑ a, w a * Real.cos ((frequency (N + 1) i - frequency (N + 1) j) * t a)) =
        if i = j then 1 else -(1 / (N : ℝ))) →
    (∀ i j : PathIndex (N + 1),
      (∑ a, w a * Real.cos ((frequency (N + 1) i + frequency (N + 1) j) * t a)) = 0) →
    ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = R.readout () () (N : ℝ)

private theorem halfRejected_fails : ¬ halfArena.Law rejected := by
  intro h
  have hv := h (N := 2) (by decide) (k := 1) (fun _ => Real.pi / 4)
    (fun _ => 1) singleton_diff singleton_sum 0 0
  change (∑ j : Fin 1, (1 : ℝ) * mixingMatrix 2 (Real.pi / 4) 0 0) = -1 at hv
  have hn : 0 ≤ ∑ j : Fin 1, (1 : ℝ) * mixingMatrix 2 (Real.pi / 4) 0 0 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Complex.normSq_nonneg _)
  linarith

private abbrev lawArena : Arena where
  signature := normalization
  Law R := ∀ {N : ℕ}, Even N →
    (∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ ((N + 1) / 2) ^ 2 + 1 ∧ Function.Injective t ∧
      (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∀ i j : PathIndex (N + 1),
        (∑ a, w a * Real.cos ((frequency (N + 1) i - frequency (N + 1) j) * t a)) =
          if i = j then 1 else -(1 / (N : ℝ))) ∧
      (∀ i j : PathIndex (N + 1),
        (∑ a, w a * Real.cos ((frequency (N + 1) i + frequency (N + 1) j) * t a)) = 0)) →
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ ((N + 1) / 2) ^ 2 + 1 ∧ Function.Injective t ∧
      (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      ∀ u v : Fin N, (∑ a, w a * mixingMatrix N (t a) u v) = R.readout () () (N : ℝ)

private theorem lawRejected_fails : ¬ lawArena.Law rejected := by
  intro h
  have hlaw := h (N := 2) (by decide)
    ⟨1, fun _ => Real.pi / 4, fun _ => 1, by decide, by decide,
      fun _ _ _ => Subsingleton.elim _ _, fun _ => by positivity, by simp, by simp,
      singleton_diff, singleton_sum⟩
  obtain ⟨k, t, w, _, _, _, _, hw, _, hmix⟩ := hlaw
  have hv : (∑ j : Fin k, w j * mixingMatrix 2 (t j) 0 0) = -1 := hmix 0 0
  have hn : 0 ≤ ∑ j : Fin k, w j * mixingMatrix 2 (t j) 0 0 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _)
  linarith

private abbrev spectrum : Signature :=
  signature ℕ (fun N => PathIndex (N + 1)) (fun _ => ℝ)

private def spectrumActual : Realization spectrum :=
  realize spectrum (fun _ N => frequency (N + 1)) (fun e => nomatch e)

private def spectrumRejected : Realization spectrum :=
  realize spectrum (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spectrumArena : Arena where
  signature := spectrum
  Law R := ∀ {N : ℕ} (hN : Even N) (i : PathIndex (N + 1)),
    eigenvalue (evenMode hN i) = R.readout () N i ∧
      eigenvalue (oddMode hN i) = -frequency (N + 1) i

private theorem spectrumRejected_fails : ¬ spectrumArena.Law spectrumRejected := by
  intro h
  have he : Even (2 : ℕ) := by decide
  have hz : eigenvalue (evenMode he firstIndex) = 0 := (h he firstIndex).1
  rw [(paired_eigenvalues he firstIndex).1, frequency_three] at hz
  norm_num at hz

private theorem spectrum_depends (R : Unit) :
    ∃ N : ℕ, ∃ i j : PathIndex (N + 1),
      spectrumActual.readout R N i ≠ spectrumActual.readout R N j := by
  let i : PathIndex 5 := ⟨1, by decide⟩
  let j : PathIndex 5 := ⟨2, by decide⟩
  refine ⟨4, i, j, ?_⟩
  change frequency 5 i ≠ frequency 5 j
  unfold frequency
  norm_num only [i, j, Nat.cast_ofNat]
  have hpi := Real.pi_pos
  have h := Real.strictAntiOn_cos
    (show 2 * Real.pi * (1 : ℝ) / 5 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show 2 * Real.pi * (2 : ℝ) / 5 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (by linarith)
  exact ne_of_gt (mul_lt_mul_of_pos_left h (by norm_num))

def fullFamily : Registration fullArena (type_of% @uniform_average_mixing_of_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_average_mixing_of_moments, rejected, fullRejected_fails⟩
  sensitivity := sensitivity _ _ _ fullRejected_fails
  dependence := normalization_depends

def fullAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_average_mixing_of_moments) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``uniform_average_mixing_of_moments "__information_unit"
  realizationName := ``fullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fullArena⟩
  objectArena := .source ⟨fullArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source fullArena ⟨fullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def halfFamily : Registration halfArena (type_of% @uniform_average_mixing_of_frequency_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_average_mixing_of_frequency_moments, rejected, halfRejected_fails⟩
  sensitivity := sensitivity _ _ _ halfRejected_fails
  dependence := normalization_depends

def halfAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_average_mixing_of_frequency_moments) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``uniform_average_mixing_of_frequency_moments "__information_unit"
  realizationName := ``halfFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfArena⟩
  objectArena := .source ⟨halfArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source halfArena ⟨halfFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lawFamily :
    Registration lawArena (type_of% @exists_uniform_average_mixing_of_frequency_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_uniform_average_mixing_of_frequency_moments, rejected, lawRejected_fails⟩
  sensitivity := sensitivity _ _ _ lawRejected_fails
  dependence := normalization_depends

def lawAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_uniform_average_mixing_of_frequency_moments)
      (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``exists_uniform_average_mixing_of_frequency_moments
    "__information_unit"
  realizationName := ``lawFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source lawArena ⟨lawFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spectrumFamily : Registration spectrumArena (type_of% @paired_eigenvalues) where
  actual := spectrumActual
  bridge := Iff.rfl
  variation := ⟨@paired_eigenvalues, spectrumRejected, spectrumRejected_fails⟩
  sensitivity := sensitivity _ _ _ spectrumRejected_fails
  dependence := spectrum_depends

def spectrumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_eigenvalues) (Realization spectrum) Unit Unit where
  unitName := Lean.Name.str ``paired_eigenvalues "__information_unit"
  realizationName := ``spectrumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source spectrumArena ⟨spectrumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrum (fun _ N => frequency (N + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
