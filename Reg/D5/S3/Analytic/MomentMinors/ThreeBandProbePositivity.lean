import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the finite three-band probe matrices. -/

namespace Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
open MeasureTheory
open scoped ComplexConjugate ComplexOrder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ → ℂ)
    (fun n => ℝ → ℝ → ℂ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ n u => @bandGram n u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private def box : ℝ → ℂ := (Set.Icc 0 1).indicator (fun _ => 1)

private theorem box_memLp : MemLp box 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
  letI : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact memLp_const 1

private theorem box_normalization : normalization box = 1 := by
  unfold normalization
  have h (x : ℝ) : ‖box x‖ ^ 2 = (Set.Icc 0 1).indicator (fun _ : ℝ => (1 : ℝ)) x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [box, hx]
  simp_rw [h]
  rw [integral_indicator_const 1 measurableSet_Icc]
  norm_num [Real.volume_Icc]

private theorem box_support : ∀ᵐ x : ℝ, x ∉ Set.Icc 0 (0 + 1) → box x = 0 := by
  filter_upwards with x hx
  simpa [box] using Set.indicator_of_notMem hx (fun _ : ℝ => (1 : ℂ))

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b r : ℝ} (hL : 0 < L) (hw : w < L) (hr : 0 ≤ r)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    (phase : ℂ) (hphase : ‖phase‖ = 1),
    let γ := Real.cos (Real.pi / (n + 1 : ℝ))
    let A := fun t : Fin n → ℝ => reading.readout () n u L r phase t
    let A0 := fun t : Fin n → ℝ => bandGram u L 0 phase t
    let lattice := fun j : Fin n => (j.val : ℝ) * L
    (∀ t, (A t - ((1 - 2 * r * γ : ℝ) : ℂ) • A0 t).PosSemidef ∧
      ((((1 + 2 * r * γ : ℝ) : ℂ) • A0 t) - A t).PosSemidef) ∧
    (∃ v : Fin n → ℂ, v ≠ 0 ∧
      readout (A lattice) v = ((1 - 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) v) ∧
    (∃ v : Fin n → ℂ, v ≠ 0 ∧
      readout (A lattice) v = ((1 + 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) v) ∧
    ((∀ t, (A t).PosSemidef) ↔ r ≤ 1 / (2 * γ))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbox := @h 2 (by decide) box box_memLp (by rw [box_normalization]; norm_num)
    2 1 0 2 (by norm_num) (by norm_num) (by norm_num) box_support 1 (by norm_num)
  have hall : ∀ t : Fin 2 → ℝ,
      (rejected.readout () 2 box 2 2 1 t).PosSemidef := by
    intro t
    change (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef
    exact Matrix.PosSemidef.zero
  have hbound := hbox.2.2.2.mp hall
  norm_num [Real.cos_pi_div_three] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, fun _ => 0, box, ?_⟩
  intro h
  have hbox := relative_gram_sharp (n := 2) (u := box) (L := 2) (w := 1) (b := 0)
    (r := 2) (by decide) box_memLp (by rw [box_normalization]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) box_support 1 (by norm_num)
  have hall (t : Fin 2 → ℝ) : (bandGram box 2 2 1 t).PosSemidef := by
    have he := congrFun (congrFun (congrFun (congrFun h 2) 2) 1) t
    change bandGram (fun _ => 0) 2 2 1 t = bandGram box 2 2 1 t at he
    rw [← he]
    have hz : bandGram (fun _ => 0) 2 2 1 t = 0 := by
      ext i j
      simp only [bandGram, Matrix.of_apply, normalization]
      simp
    rw [hz]
    exact Matrix.PosSemidef.zero
  have hbound := hbox.2.2.2.mp hall
  norm_num [Real.cos_pi_div_three] at hbound

def source : Registration arena (type_of% @relative_gram_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@relative_gram_sharp, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@relative_gram_sharp) (Realization signature) Unit Unit where
  unitName := `ThreeBandProbePositivity.sharp.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n u => @bandGram n u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "value", "body",
        "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
