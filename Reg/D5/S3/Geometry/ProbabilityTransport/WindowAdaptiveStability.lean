import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability

/-! Source-bound mean observations for the bounded-error recovery laws. -/

noncomputable section

open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open FiniteRateDelayStability (activation finiteMean pairedCommand)
open WindowAdaptiveStability (exists_noisy_scan)
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability

namespace FiniteRates

abbrev Parameters := Σ n : ℕ, Σ _ : Fin (n+1) → ℝ,
  Σ _ : List ℝ → ℝ, Σ _ : List ℝ, Σ _ : ℝ, ℕ

abbrev signature : Signature where
  Params := Parameters
  State param := Fin (param.1+1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ param p => finiteMean param.2.1 p param.2.2.2.2.1
    (param.2.2.1 (param.2.2.2.1.take param.2.2.2.2.2))) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (rate : Fin (n+1) → ℝ) (b : ℝ),
    0 < b → (∀ j, 0 < rate j) → (∀ i j, i < j → 4*b ≤ activation rate j - activation rate i) →
    ∃ (step : List ℝ → ℝ) (C : ℝ), 0 < C ∧
      (∀ history, ∃ i : Fin (n+1) × Fin 2, step history = pairedCommand rate b i) ∧
      ∀ (h : List ℝ), h.length = n+1 → ∀ (p q : Fin (n+1) → ℝ) (x y η : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j,p j)=1 → (∑ j,q j)=1 →
      |x|≤b → |y|≤b → 0 ≤ η →
      (∀ l (hl : l < h.length), |R.readout () ⟨n,rate,step,h,x,l⟩ p - h[l]| ≤ η) →
      (∀ l (hl : l < h.length), |R.readout () ⟨n,rate,step,h,y,l⟩ q - h[l]| ≤ η) →
      |x-y| ≤ C*η ∧ ∀ j, |p j-q j| ≤ C*η

private theorem bridge : (type_of% @exists_noisy_scan) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨step,C,_,_,hEstimate⟩ := h (n := 0) (fun _ => 1) 1 (by norm_num) (by intros; norm_num)
    (by
      intro i j hij
      exfalso
      exact (Fin.fin_one_eq_zero i ▸ Fin.fin_one_eq_zero j ▸ hij).false)
  have bad := hEstimate (List.replicate 1 0) rfl (fun _ => 1) (fun _ => 1) 0 1 0
    (by intros; norm_num) (by intros; norm_num) (by simp) (by simp)
    (by norm_num) (by norm_num) le_rfl
    (by
      intro l hl
      simp only [rejected, realize, List.getElem_replicate, sub_self, abs_zero, le_refl])
    (by
      intro l hl
      simp only [rejected, realize, List.getElem_replicate, sub_self, abs_zero, le_refl])
  norm_num at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0,fun _ => 1,fun _ => Real.log 2 + 1,[],0,0⟩, fun _ => 0, fun _ => 1, ?_⟩
  simp only [actual, realize, finiteMean, zero_mul, one_mul, mul_one, add_zero, ne_eq]
  have harg : Real.log 2 + 1 - Real.log 2 = 1 := by ring
  rw [harg, max_eq_right zero_le_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hpos : 0 < Real.log 2 / Real.sqrt 2 * Real.sinh 1 := mul_pos (div_pos hlog hroot) hs
  simpa [Fin.sum_univ_succ] using hpos.ne

def source : Registration arena (type_of% @exists_noisy_scan) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exists_noisy_scan), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_noisy_scan) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability.FiniteRates.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability.FiniteRates.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability
    definition := none
    coordinates := #[0, 1, 6, 8, 12, 22]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteRates

end Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability
