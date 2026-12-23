import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependence of the optimizing paths on the normalized cost profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
  (scale_optimizer_paths_at_one endpoint_optimizer_sqrt_brackets)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev pathSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def pathActual : Realization pathSignature :=
  realize pathSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def pathZero : Realization pathSignature :=
  realize pathSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def pathArena : Arena where
  signature := pathSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∃ A B : ℝ → ℝ,
        A 1 = a 1 ∧ B 1 = b 1 ∧ ContDiffAt ℝ 1 A 1 ∧ ContDiffAt ℝ 1 B 1 ∧
        A =ᶠ[𝓝[Iic 1] 1] a ∧ B =ᶠ[𝓝[Iic 1] 1] b ∧
        HasDerivAt A
          (-deriv (fun t => deriv (profile t) (a 1)) 1 /
            iteratedDeriv 2 (profile 1) (a 1)) 1

private theorem pathZero_rejected : ¬ pathArena.Law pathZero := by
  let a (t : ℝ) : ℝ := if t = 1 then 1 / 2 else 1 / 3
  let b (_ : ℝ) : ℝ := 1 / 4
  intro h
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    constructor
    · unfold a
      split <;> norm_num
    · intro x _
      change (0 : ℝ) ≤ 0
      exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  obtain ⟨A, _, hA, _, hs, _, he, _, _⟩ := h a b ha hb
  have hre : A =ᶠ[𝓝[Iio 1] 1] (fun _ => 1 / 3) := by
    have hsub : 𝓝[Iio 1] (1 : ℝ) ≤ 𝓝[Iic 1] 1 :=
      nhdsWithin_mono _ Iio_subset_Iic_self
    have hm : ∀ᶠ t in 𝓝[Iio 1] (1 : ℝ), t < 1 := self_mem_nhdsWithin
    filter_upwards [he.filter_mono hsub, hm] with t ht ht'
    simpa [a, ht'.ne] using ht
  have hlim : Tendsto A (𝓝[Iio 1] 1) (𝓝 (1 / 3)) :=
    tendsto_const_nhds.congr' hre.symm
  have heq := tendsto_nhds_unique hs.continuousAt.continuousWithinAt hlim
  rw [hA] at heq
  norm_num [a] at heq

private theorem pathDependence : ObservationalDependence pathSignature pathActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def pathFamily : Registration pathArena (type_of% @scale_optimizer_paths_at_one) where
  actual := pathActual
  bridge := Iff.rfl
  variation := ⟨scale_optimizer_paths_at_one, pathZero, pathZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pathArena.Law
    pathActual pathZero pathZero_rejected
  dependence := pathDependence

set_option linter.style.longLine false in
def pathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_optimizer_paths_at_one) (Realization pathSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.scale_optimizer_paths_at_one.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.pathFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨pathFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pathSignature pathActual.readout pathActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev bracketSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def bracketActual : Realization bracketSignature :=
  realize bracketSignature (fun _ _ => normalizedCost 1) (fun e => nomatch e)

private def bracketZero : Realization bracketSignature :=
  realize bracketSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def bracketArena : Arena where
  signature := bracketSignature
  Law R :=
    let profile := R.readout () ()
    ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
      IsMinOn profile (Ioo 0 1) a →
      IsMinOn (quadraticGapQuotient profile a) (Ioo 0 1) b →
      Real.sqrt (1 - a) ∈ Icc (54341393 / 100000000) (54341394 / 100000000) ∧
      Real.sqrt (1 - b) ∈ Icc (64051 / 100000) (64052 / 100000)

private theorem bracketZero_rejected : ¬ bracketArena.Law bracketZero := by
  intro law
  let r : ℝ := 1 / 2
  have hr : r ∈ Ioo 0 1 := by norm_num [r]
  have hcost : IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) r := by
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hgap : IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) r) (Ioo 0 1) r := by
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) r r ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) r x
    simp [quadraticGapQuotient]
  have hu := (law hr hr hcost hgap).1.2
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 54341394 / 100000000)] at hu
  norm_num [r] at hu

private theorem bracketDependence : ObservationalDependence bracketSignature bracketActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 3/4, 5/9, ?_⟩
  intro h
  change normalizedCost 1 (3/4) = normalizedCost 1 (5/9) at h
  unfold normalizedCost at h
  norm_num [show (1:ℝ) - 1*(3/4) = (1/2)^2 by norm_num,
    show (1:ℝ) - 1*(5/9) = (2/3)^2 by norm_num] at h

def bracketFamily : Registration bracketArena (type_of% @endpoint_optimizer_sqrt_brackets) where
  actual := bracketActual
  bridge := Iff.rfl
  variation := ⟨endpoint_optimizer_sqrt_brackets, bracketZero, bracketZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity bracketArena.Law
    bracketActual bracketZero bracketZero_rejected
  dependence := bracketDependence

set_option linter.style.longLine false in
def bracketAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_optimizer_sqrt_brackets) (Realization bracketSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.endpoint_optimizer_sqrt_brackets.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.bracketFamily
  realizationSource := none
  generated := false
  arena := .source ⟨bracketArena⟩
  objectArena := .source ⟨bracketArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bracketArena ⟨bracketFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bracketSignature bracketActual.readout bracketActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
