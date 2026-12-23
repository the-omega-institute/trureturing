import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus

/-! Source-bound audit of the oriented axis in the skew-locus characterization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Metric SmarandacheSkewSphereLocus LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped RealInnerProductSpace

noncomputable section
universe u

namespace Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus

abbrev Parameters := Σ E : Type u, Σ n : NormedAddCommGroup E,
  Σ _ : @InnerProductSpace ℝ E _ n.toSeminormedAddCommGroup, E

abbrev Parameters.carrier (p : Parameters.{u}) := p.1
abbrev Parameters.normed (p : Parameters.{u}) : NormedAddCommGroup p.carrier := p.2.1
attribute [instance] Parameters.normed

abbrev Parameters.inner (p : Parameters.{u}) : InnerProductSpace ℝ p.carrier := p.2.2.1
attribute [instance] Parameters.inner

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.carrier
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.carrier
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p c₂ => axisUnit p.2.2.2 c₂) (fun e => nomatch e)

def observed (obs : Realization signature.{u}) {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c₁ c₂ : E) : E :=
  obs.readout () ⟨E, inferInstance, inferInstance, c₁⟩ c₂

abbrev arena : Arena where
  signature := signature.{u}
  Law obs := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (_hE : Module.finrank ℝ E = 3)
    (c₁ c₂ b b' : E) (r₁ r₂ k : ℝ) (_hc : c₁ ≠ c₂) (_hk : 0 < k)
    (_hb₁ : b ∈ sphere c₁ r₁) (_hb₂ : b ∈ sphere c₂ r₂)
    (_hb'₁ : b' ∈ sphere c₁ r₁) (_hb'₂ : b' ∈ sphere c₂ r₂) (_hb : b' ≠ b) (x : E),
    let o := ratioPoint k c₁ c₂
    let R := dist b o
    let e := observed obs c₁ c₂
    InLocus c₁ c₂ r₁ r₂ k x ↔ x ∈ sphere o R ∧ x ≠ o + R • e ∧ x ≠ o - R • e

private theorem actual_bridge : (type_of% @result.{u}) ↔ arena.{u}.Law actual.{u} := by
  rfl

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 3))

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let i : TestSpace.{u} := EuclideanSpace.single (ULift.up (0 : Fin 3)) 1
  let j : TestSpace.{u} := EuclideanSpace.single (ULift.up (1 : Fin 3)) 1
  have hii : ‖i‖ = 1 := by simp [i]
  have hjj : ‖j‖ = 1 := by simp [j]
  have hij : ⟪i,j⟫ = 0 := by simp [i, j, EuclideanSpace.inner_single_left]
  have hji := (real_inner_comm i j).trans hij
  have hi : i ≠ 0 := by intro h; simp [h] at hii
  have hc : -i ≠ i := by
    intro h
    have ht : (2 : ℝ) • i = 0 := calc
      (2 : ℝ) • i = i - -i := by module
      _ = 0 := sub_eq_zero.mpr h.symm
    exact hi ((smul_eq_zero.mp ht).resolve_left (by norm_num))
  have hb : -j ≠ j := by
    intro h
    have ht : (2 : ℝ) • j = 0 := calc
      (2 : ℝ) • j = j - -j := by module
      _ = 0 := sub_eq_zero.mpr h.symm
    have hj : j ≠ 0 := by intro hzero; simp [hzero] at hjj
    exact hj ((smul_eq_zero.mp ht).resolve_left (by norm_num))
  let r := ‖j + i‖
  have h₁ : j ∈ sphere (-i) r := by simp [r, sub_neg_eq_add]
  have h₂ : j ∈ sphere i r := by
    rw [mem_sphere, dist_eq_norm]
    have hs := norm_add_sq_real j i
    have ht := norm_sub_sq_real j i
    dsimp [r]
    nlinarith [norm_nonneg (j + i), norm_nonneg (j - i)]
  have h₁' : -j ∈ sphere (-i) r := by
    rwa [mem_sphere, dist_eq_norm, show -j - -i = -(j - i) by abel, norm_neg,
      ← dist_eq_norm, ← mem_sphere]
  have h₂' : -j ∈ sphere i r := by
    rwa [mem_sphere, dist_eq_norm, show -j - i = -(j - -i) by abel, norm_neg,
      ← dist_eq_norm, ← mem_sphere]
  have ho : ratioPoint 1 (-i) i = 0 := by unfold ratioPoint; module
  have he : axisUnit (-i) i = i := by
    unfold axisUnit
    rw [show i - -i = (2 : ℝ) • i by module, norm_smul, hii, mul_one, smul_smul]
    norm_num
  have hdim : Module.finrank ℝ TestSpace.{u} = 3 := by simp [TestSpace]
  have hk : (0 : ℝ) < 1 := one_pos
  have observed_pole := (h hdim (-i) i j (-j) r r 1 hc hk h₁ h₂ h₁' h₂' hb i).mpr (by
    simp [ho, hii, hjj, hi, observed, rejected, realize])
  have excluded_pole :=
    ((result hdim (-i) i j (-j) r r 1 hc hk h₁ h₂ h₁' h₂' hb i).mp observed_pole).2.1
  simp [ho, he, hjj] at excluded_pole

def evidence : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := actual_bridge
  variation := ⟨actual_bridge.mp @result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j role)).elim, rfl, rejected_law⟩
    · intro role
      exact nomatch role
  dependence := by
    intro role
    cases role
    let v : TestSpace.{u} := EuclideanSpace.single (ULift.up (0 : Fin 3)) 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hvne : v ≠ 0 := by intro h; simp [h] at hv
    refine ⟨⟨TestSpace.{u}, inferInstance, inferInstance, 0⟩, v, -v, ?_⟩
    change axisUnit 0 v ≠ axisUnit 0 (-v)
    simp only [axisUnit, sub_zero, norm_neg, hv, inv_one, one_smul]
    intro h
    have ht : (2 : ℝ) • v = 0 := calc
      (2 : ℝ) • v = v - -v := by module
      _ = 0 := sub_eq_zero.mpr h
    exact hvne ((smul_eq_zero.mp ht).resolve_left (by norm_num))

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (type_of% actual.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c₂ => axisUnit p.2.2.2 c₂) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value"]
      stateBinder := 6, functionOperand := false, stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
