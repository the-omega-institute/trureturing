import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
import D5.S3.Zeros.GRH

/-! The complete positive-width cosine trace is the observable in the background formula. -/

noncomputable section

open LeanInformationAudit Real Set Filter
open scoped Topology ContDiff
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualZero)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelGlobalStrictPositivity
  (actual_cosine_hasSum)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
  (actualTrace clippedRamp exists_background)

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ η => actualTrace η) Empty.elim

private def cut : ℝ := log 2 / 2

def rejected : Realization signature :=
  realize signature (fun _ _ _ t => if t ≤ cut then 0 else 1) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η : ℝ}, 0 < η →
    ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Ioo 0 (log 4)) ∧
      ∀ t ∈ Ioo 0 (log 4), R.readout () () η t =
        B t + (log 2 / sqrt 2) * clippedRamp η (log 2) t +
        (log 3 / sqrt 3) * clippedRamp η (log 3) t

private theorem bridge : (type_of% @exists_background) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, hB, hEq⟩ := h (η := 1) (by norm_num)
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog₃ : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have hlog₄ : log 2 < log 4 := log_lt_log (by norm_num) (by norm_num)
  have hql : 0 < cut := by unfold cut; linarith
  have hqu : cut < log 2 := by unfold cut; linarith
  have hcut : cut ∈ Ioo 0 (log 4) := ⟨hql, hqu.trans hlog₄⟩
  have hvalue (t : ℝ) (ht : t ∈ Ioo 0 (log 2)) :
      (if t ≤ cut then 0 else 1) = B t := by
    have he := hEq t ⟨ht.1, ht.2.trans hlog₄⟩
    simpa only [rejected, realize, clippedRamp, max_eq_left (sub_nonpos.mpr ht.2.le),
      max_eq_left (sub_nonpos.mpr (ht.2.trans hlog₃).le), mul_zero, sinh_zero,
      zero_div, add_zero] using he
  have hb₀ : B cut = 0 := by simpa using (hvalue cut ⟨hql, hqu⟩).symm
  have hnear : Ioo 0 (log 2) ∈ 𝓝[>] cut :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hql, hqu⟩)
  have hright : Tendsto B (𝓝[>] cut) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnear, self_mem_nhdsWithin (s := Ioi cut)] with t ht hd
    have hnc : ¬ t ≤ cut := not_le.mpr hd
    simpa only [ite_eq_right hnc] using hvalue t ht
  have hc := (hB.continuousOn cut hcut).continuousAt (isOpen_Ioo.mem_nhds hcut)
  have hh := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hright
  rw [hb₀] at hh
  exact zero_ne_one hh

private theorem trace_changes : actualTrace 2 0 < actualTrace 1 0 := by
  let γ : ℕ → ℝ := fun i => (actualZero i).im
  have hBase : Summable (fun i => 1 / (1/4 + γ i ^ 2)) := by
    have hh := (Complex.hasSum_ofReal.mp
      (actual_cosine_hasSum _root_.D5.S3.Zeros.GRH.riemannHypothesis 0)).summable
    simpa only [γ, mul_zero, cos_zero, mul_one] using hh
  have hsm : Summable (fun i => 1 / (1 + γ i ^ 2)) := by
    apply hBase.of_nonneg_of_le (fun i => by positivity)
    intro i
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLt (i : ℕ) : 1 / (4 + γ i ^ 2) < 1 / (1 + γ i ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hh := hsm.tsum_lt_tsum_of_nonneg (i := 0) (fun i => by positivity)
    (fun i => (hLt i).le) (hLt 0)
  simpa only [actualTrace, γ, mul_zero, cos_zero, mul_one, one_pow,
    show (2 : ℝ)^2 = 4 by norm_num] using hh

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),2,1,?_⟩
  intro same
  exact (ne_of_lt trace_changes) (congrFun same 0)

def source : Registration arena (type_of% @exists_background) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exists_background), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_background) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
