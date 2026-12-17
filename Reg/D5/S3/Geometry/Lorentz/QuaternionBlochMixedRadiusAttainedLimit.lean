import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped InnerProductSpace Topology
open Filter Set
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius (aligned_mixed_radius_secant)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)


open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit.MixedJacobian
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit.MixedRadiusAudit
  (mixedMaximum)

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit

private theorem withinDomain_neBot {A : ℝ} (hA : 0 < A) : (withinDomain A).NeBot := by
  have hm : map (Subtype.val : Ico 0 A → ℝ) (withinDomain A) = 𝓝[Ico 0 A] A := by
    rw [withinDomain, subtype_coe_map_comap]
    exact inf_eq_left.mpr (le_principal_iff.mpr self_mem_nhdsWithin)
  by_contra! hb
  rw [hb, Filter.map_bot, nhdsWithin_Ico_eq_nhdsLT hA] at hm
  exact (nhdsLT_neBot_of_exists_lt ⟨0, hA⟩).ne hm.symm

private abbrev axis : BlochVec := EuclideanSpace.single 2 1
private abbrev meridian : BlochVec := EuclideanSpace.single 0 1
private theorem axes :
    ‖axis‖ = 1 ∧ ‖meridian‖ = 1 ∧ ⟪axis, meridian⟫_ℝ = 0 := by
  let ho : Orthonormal ℝ (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  exact ⟨ho.norm_eq_one 2, ho.norm_eq_one 0, ho.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)⟩

private abbrev physical : BlochVec → BlochVec :=
  blochFilter (ordered axis (1/2) 0)

private theorem aligned (x : BlochVec) (hx : ‖x‖ ≤ 1) :
    physical x = alignedMap axis (4/5) (3/5) x := by
  have h := (aligned_normalized axis axes.1 (1/2) 0 (by norm_num) (by norm_num)
    le_rfl zero_lt_one x hx).2
  have hk : axial (gain (1/2) 0) = 4/5 := by norm_num [axial, gain]
  have hh : transverse (gain (1/2) 0) = 3/5 := by norm_num [transverse, gain]
  rwa [hk, hh] at h

private theorem sphere_output_norm (x : BlochVec) (hx : ‖x‖ = 1) :
    ‖physical x‖ = 1 := by
  rw [aligned x hx.le]
  let z := ⟪axis, x⟫_ℝ
  let d : ℝ := 1 + (4/5)*z
  let c : ℝ := 4/5 + (1 - 3/5)*z
  have habs := abs_real_inner_le_norm axis x
  rw [axes.1, hx, one_mul] at habs
  have hz : -1 ≤ z := (abs_le.mp habs).1
  have hd : 0 < d := by dsimp [d]; linarith
  have hinner : ⟪x, axis⟫_ℝ = z := real_inner_comm axis x
  have hsq : ‖(3/5 : ℝ) • x + c • axis‖^2 = d^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, hx, axes.1, hinner]
    norm_num [c, d, Real.norm_eq_abs]
    ring
  have hn : ‖(3/5 : ℝ) • x + c • axis‖ = d :=
    (sq_eq_sq₀ (norm_nonneg _) hd.le).mp hsq
  change ‖d⁻¹ • ((3/5 : ℝ) • x + c • axis)‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hn]
  exact inv_mul_cancel₀ hd.ne'

private theorem axial_formula (t : ℝ) (ht : |t| ≤ 1) :
    physical (t • axis) = ((t + 4/5)/(1 + (4/5)*t)) • axis := by
  rw [aligned _ (by simpa [norm_smul, Real.norm_eq_abs, axes.1] using ht)]
  rw [alignedMap, axialDen, real_inner_smul_right, real_inner_self_eq_norm_sq, axes.1]
  rw [smul_smul, ← add_smul, smul_smul]
  congr 1
  ring

private theorem maximum_attained (B : Ico (0 : ℝ) 1) :
    IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = 1 ∧ ‖y‖ = B.val ∧
      L = ‖physical x - physical y‖ / ‖x - y‖} (mixedMaximum physical 1 B.val) := by
  obtain ⟨p, hp, q, hq, hplanar, hgreat⟩ :=
    aligned_mixed_radius_secant axis meridian axes.1 axes.2.1 axes.2.2
      (1/2) 0 1 B.val (by norm_num) (by norm_num) le_rfl zero_lt_one
      B.property.1 B.property.2 le_rfl
  rw [mixedMaximum, hgreat.csSup_eq]
  exact hgreat

private theorem south_axis_secant (B : Ico (0 : ℝ) 1) :
    (9/5 : ℝ) / (1 - (4/5)*B.val) ≤ mixedMaximum physical 1 B.val := by
  let β : ℝ := B.val
  have hb0 : 0 ≤ β := B.property.1
  have hb1 : β < 1 := B.property.2
  have hδ : 0 < 1 - (4/5)*β := by linarith
  let g : ℝ := (-β + 4/5)/(1 - (4/5)*β)
  have hg_eq : 1 + g = (9/5) * (1 - β) / (1 - (4/5)*β) := by
    apply (eq_div_iff hδ.ne').2
    rw [add_mul, one_mul]
    change 1 - (4/5)*β + ((-β + 4/5)/(1 - (4/5)*β)) * (1 - (4/5)*β) = _
    rw [div_mul_cancel₀ _ hδ.ne']
    ring
  have hg : 0 < 1 + g := by
    rw [hg_eq]
    exact div_pos (mul_pos (by norm_num) (by linarith)) hδ
  have hx : ‖(-1 : ℝ) • axis‖ = 1 := by norm_num [norm_smul, axes.1]
  have hy : ‖(-β) • axis‖ = β := by simp [norm_smul, axes.1, abs_of_nonneg hb0]
  have hfx : physical ((-1 : ℝ) • axis) = (-1 : ℝ) • axis := by
    rw [axial_formula _ (by norm_num)]
    norm_num
  have hfy : physical ((-β) • axis) = g • axis := by
    rw [axial_formula _ (by simpa [abs_of_nonneg hb0] using hb1.le)]
    simp [g, sub_eq_add_neg]
  have hquot :
      ‖physical ((-1 : ℝ) • axis) - physical ((-β) • axis)‖ /
        ‖(-1 : ℝ) • axis - (-β) • axis‖ = (9/5 : ℝ) / (1 - (4/5)*β) := by
    rw [hfx, hfy, ← sub_smul, ← sub_smul, norm_smul, norm_smul, axes.1, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : -1 - g < 0),
      abs_of_neg (by linarith : -1 - -β < 0)]
    rw [show -(-1 - g) = 1 + g by ring, show -(-1 - -β) = 1 - β by ring, hg_eq]
    apply (div_eq_iff (show (1 : ℝ) - β ≠ 0 by linarith)).2
    ring
  rw [← hquot]
  exact (maximum_attained B).2 ⟨(-1 : ℝ) • axis, (-β) • axis, hx, hy, rfl⟩

private abbrev B₀ : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
private abbrev B₁ : Ico (0 : ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩

private theorem center_readout : mixedMaximum physical 1 B₀.val = 9/5 := by
  apply le_antisymm
  · obtain ⟨x, y, hx, hy, hval⟩ := (maximum_attained B₀).1
    have hy0 : y = 0 := norm_eq_zero.mp hy
    have hf0 : physical 0 = (4/5 : ℝ) • axis := by
      have h := axial_formula 0 (by norm_num)
      simpa using h
    rw [hval, hy0, sub_zero, hx, div_one, hf0]
    calc
      _ ≤ ‖physical x‖ + ‖(4/5 : ℝ) • axis‖ := norm_sub_le _ _
      _ = _ := by norm_num [sphere_output_norm x hx, norm_smul, axes.1]
  · simpa using south_axis_secant B₀

private theorem radius_dependence :
    mixedMaximum physical 1 B₀.val < mixedMaximum physical 1 B₁.val := by
  have hb := south_axis_secant B₁
  norm_num at hb
  rw [center_readout]
  linarith

private theorem limit_lower_bound {L : ℝ}
    (h : Tendsto (fun B : Ico (0 : ℝ) 1 => mixedMaximum physical 1 B.val)
      (withinDomain 1) (𝓝 L)) : 3 ≤ L := by
  let : (withinDomain (1 : ℝ)).NeBot := withinDomain_neBot zero_lt_one
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  have hev : ∀ᶠ B : Ico (0 : ℝ) 1 in withinDomain 1, (1/2 : ℝ) < B.val := by
    exact (tendsto_comap.eventually (nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))))
  filter_upwards [hev] with B hB
  refine le_trans ?_ (south_axis_secant B)
  apply (le_div_iff₀ (show 0 < 1 - (4/5)*B.val by linarith [B.property.2])).2
  linarith

open scoped InnerProductSpace Topology
open Filter Set
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned (ordered gain axial transverse)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit






private abbrev Params := Sigma fun _ : BlochVec => Sigma fun _ : ℝ => Sigma fun _ : ℝ => ℝ

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun p => Ico 0 p.2.2.2) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p B =>
    mixedMaximum (blochFilter (ordered p.1 p.2.1 p.2.2.1)) p.2.2.2 B.val)
    (fun e => nomatch e)

/-- Keep all filter parameters and the outer radius, but read every state at radius zero. -/
private def centerHold : Realization signature :=
  realize signature (fun _ p _ =>
    mixedMaximum (blochFilter (ordered p.1 p.2.1 p.2.2.1)) p.2.2.2 0)
    (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (e j : BlochVec), ‖e‖ = 1 → ‖j‖ = 1 → ⟪e, j⟫_ℝ = 0 →
    ∀ (a b A : ℝ), 0 ≤ a → a < 1 → 0 ≤ b → b < 1 → 0 < A → A ≤ 1 →
    let J := jacobian e (axial (gain a b)) (transverse (gain a b))
    let M := fun B : Ico 0 A => R.readout () ⟨e, a, b, A⟩ B
    ∃ L : ℝ,
      IsGreatest ((fun x => ‖J x‖) '' Metric.sphere (0 : BlochVec) A) L ∧
      IsGreatest ((fun x => ‖J x‖) '' Metric.closedBall (0 : BlochVec) A) L ∧
      Tendsto M (withinDomain A) (𝓝 L) ∧ Tendsto M (leftDomain A) (𝓝 L)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem centerHold_fails : ¬ law centerHold := by
  intro hbad
  have ha₀ : (0 : ℝ) ≤ 1/2 := by norm_num
  have ha₁ : (1/2 : ℝ) < 1 := by norm_num
  obtain ⟨L, hActualSphere, _, hActualLimit, _⟩ :=
    aligned_mixed_radius_attained_left_limit axis meridian axes.1 axes.2.1 axes.2.2
      (1/2) 0 1 ha₀ ha₁ le_rfl zero_lt_one zero_lt_one le_rfl
  obtain ⟨K, hBadSphere, _, hBadLimit, _⟩ :=
    hbad axis meridian axes.1 axes.2.1 axes.2.2
      (1/2) 0 1 ha₀ ha₁ le_rfl zero_lt_one zero_lt_one le_rfl
  have hLK : L = K := hActualSphere.unique hBadSphere
  have hLower : 3 ≤ L := limit_lower_bound hActualLimit
  change Tendsto (fun _ : Ico (0 : ℝ) 1 =>
    mixedMaximum (blochFilter (ordered axis (1/2) 0)) 1 0) (withinDomain 1) (𝓝 K) at hBadLimit
  have hCenter : mixedMaximum (blochFilter (ordered axis (1/2) 0)) 1 0 = 9/5 :=
    center_readout
  rw [hCenter] at hBadLimit
  let : (withinDomain (1 : ℝ)).NeBot := withinDomain_neBot zero_lt_one
  have hK : K = 9/5 := tendsto_nhds_unique hBadLimit tendsto_const_nhds
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨⟨axis, 1/2, 0, 1⟩, B₀, B₁, radius_dependence.ne⟩

def attainedLimitSource :
    Registration arena (type_of% aligned_mixed_radius_attained_left_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨aligned_mixed_radius_attained_left_limit, centerHold, centerHold_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity law actual centerHold centerHold_fails
  dependence := dependence

def attainedLimitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      aligned_mixed_radius_attained_left_limit (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit.aligned_mixed_radius_attained_left_limit.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit.attainedLimitSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨attainedLimitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B =>
    mixedMaximum (blochFilter (ordered p.1 p.2.1 p.2.2.1)) p.2.2.2 B.val)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit
    definition := none
    coordinates := #[0, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit
