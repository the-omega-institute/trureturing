import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus

/-! Source-bound audit of constructibility along a skew line. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Metric SmarandacheSkewSphereLocus LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped RealInnerProductSpace

noncomputable section
universe u

namespace Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus

abbrev Parameters := Σ E : Type u, Σ n : NormedAddCommGroup E,
  Σ _ : @InnerProductSpace ℝ E _ n.toSeminormedAddCommGroup, E × E × ℝ × ℝ × ℝ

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
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p x =>
    let ⟨c₁, c₂, r₁, r₂, k⟩ := p.2.2.2
    @decide (InLocus c₁ c₂ r₁ r₂ k x) (Classical.propDecidable _)) (fun e => nomatch e)

def observed (obs : Realization signature.{u}) {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : E) (r₁ r₂ k : ℝ) (x : E) : Prop :=
  obs.readout () ⟨E, inferInstance, inferInstance, c₁, c₂, r₁, r₂, k⟩ x = true

abbrev arena : Arena where
  signature := signature.{u}
  Law obs := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (_hE : Module.finrank ℝ E = 3)
    (c₁ c₂ b b' : E) (r₁ r₂ k : ℝ) (_hc : c₁ ≠ c₂) (_hk : 0 < k)
    (_hb₁ : b ∈ sphere c₁ r₁) (_hb₂ : b ∈ sphere c₂ r₂)
    (_hb'₁ : b' ∈ sphere c₁ r₁) (_hb'₂ : b' ∈ sphere c₂ r₂) (_hb : b' ≠ b) (x : E),
    let o := ratioPoint k c₁ c₂
    let R := dist b o
    let e := axisUnit c₁ c₂
    observed obs c₁ c₂ r₁ r₂ k x ↔ x ∈ sphere o R ∧ x ≠ o + R • e ∧ x ≠ o - R • e

private theorem actual_bridge : (type_of% @result.{u}) ↔ arena.{u}.Law actual.{u} := by
  simp only [observed, actual, realize, decide_eq_true_eq]

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 3))

private theorem locus_changes : ∃ (c₁ c₂ x y : TestSpace.{u}) (r : ℝ),
    InLocus c₁ c₂ r r 1 x ∧ ¬ InLocus c₁ c₂ r r 1 y ∧
    ∀ obs : Realization signature.{u}, arena.Law obs → observed obs c₁ c₂ r r 1 x := by
  let i : TestSpace.{u} := EuclideanSpace.single (ULift.up (0 : Fin 3)) 1
  let j : TestSpace.{u} := EuclideanSpace.single (ULift.up (1 : Fin 3)) 1
  have hii : ‖i‖ = 1 := by simp [i]
  have hjj : ‖j‖ = 1 := by simp [j]
  have hij : ⟪i,j⟫ = 0 := by simp [i, j, EuclideanSpace.inner_single_left]
  have hji := (real_inner_comm i j).trans hij
  have hi : i ≠ 0 := by intro h; simp [h] at hii
  have hj : j ≠ 0 := by intro h; simp [h] at hjj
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
  have hjpos : j ≠ i := by
    intro h
    rw [h, real_inner_self_eq_norm_sq, hii] at hji
    norm_num at hji
  have hjneg : j ≠ -i := by
    intro h
    rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hii] at hji
    norm_num at hji
  have hgeo : j ∈ sphere (ratioPoint 1 (-i) i) (dist j (ratioPoint 1 (-i) i)) ∧
      j ≠ ratioPoint 1 (-i) i + dist j (ratioPoint 1 (-i) i) • axisUnit (-i) i ∧
      j ≠ ratioPoint 1 (-i) i - dist j (ratioPoint 1 (-i) i) • axisUnit (-i) i := by
    simp [ho, he, hjj, hjpos, hjneg]
  have hdim : Module.finrank ℝ TestSpace.{u} = 3 := by simp [TestSpace]
  have hk : (0 : ℝ) < 1 := one_pos
  refine ⟨-i, i, j, i, r, (result hdim (-i) i j (-j) r r 1 hc hk h₁ h₂ h₁' h₂' hb j).mpr hgeo, ?_, ?_⟩
  · intro h
    have hp := ((result hdim (-i) i j (-j) r r 1 hc hk h₁ h₂ h₁' h₂' hb i).mp h).2.1
    simp [ho, he, hjj] at hp
  · intro obs h
    exact (h hdim (-i) i j (-j) r r 1 hc hk h₁ h₂ h₁' h₂' hb j).mpr hgeo

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨c₁, c₂, x, _, r, _, _, hx⟩ := locus_changes.{u}
  simpa [observed, rejected, realize] using hx rejected h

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
    classical
    intro role
    cases role
    obtain ⟨c₁, c₂, x, y, r, hx, hy, _⟩ := locus_changes.{u}
    refine ⟨⟨TestSpace.{u}, inferInstance, inferInstance, c₁, c₂, r, r, 1⟩, x, y, ?_⟩
    change decide (InLocus c₁ c₂ r r 1 x) ≠ decide (InLocus c₁ c₂ r r 1 y)
    simp [hx, hy]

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
  readout := some (realize signature (fun _ p x =>
    let ⟨c₁, c₂, r₁, r₂, k⟩ := p.2.2.2
    @decide (InLocus c₁ c₂ r₁ r₂ k x) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
    definition := none
    coordinates := #[0, 5, 6, 9, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"],
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
