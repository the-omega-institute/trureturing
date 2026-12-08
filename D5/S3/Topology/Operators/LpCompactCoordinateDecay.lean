/- GID: D5/S3/Topology/Operators/LpCompactCoordinateDecay
   generality: G
   mirror-B: D5/B/S3/Topology/Operators/LpCompactCoordinateDecay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compact operators have cofinally vanishing diagonal coordinate compressions. -/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Diagonal coordinate compressions of compact operators

The finite exponent argument uses compact uniform convergence of coordinate norms.
At infinity, finite covers and bounded sums of distinct-coordinate inputs force decay.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal lp UniformConvergence

namespace LpCompactCoordinateDecay

universe u v w z
variable {I : Type u} {𝕜 : Type v} [RCLike 𝕜]
  {E : I → Type w} {F : I → Type z}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
private theorem norm_decay_finite (hp : p ≠ ∞)
    (K : lp E p →L[𝕜] lp F p) (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ ‖(lp.evalCLM 𝕜 F p i).comp
      (K.comp (lp.singleContinuousLinearMap 𝕜 E p i))‖) cofinite (𝓝 0) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let H : I → C → ℝ := fun i x ↦ ‖(x : lp F p) i‖
  have hLip (i : I) : LipschitzWith 1 (H i) := by
    have heval : LipschitzWith 1 (fun x : C ↦ (x : lp F p) i) := by
      simpa only [one_mul, Function.comp_def] using (lp.lipschitzWith_one_eval p i).comp
        isometry_subtype_coe.lipschitzWith
    simpa only [one_mul, Function.comp_def, H] using lipschitzWith_one_norm.comp heval
  have heq : Equicontinuous H := by
    apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun r ↦ r) tendsto_id H ?_
    intro x y i
    simpa only [NNReal.coe_one, one_mul] using (hLip i).dist_le_mul x y
  have hpoint : Tendsto H cofinite (𝓝 (fun _ ↦ 0)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hs := ((lp.memℓp (x : lp F p)).summable hpr).tendsto_cofinite_zero
    have hr := hs.rpow_const_nhds_zero (inv_pos.mpr hpr)
    simpa only [H, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpr.ne',
      Real.rpow_one] using hr
  have hu := (heq.tendsto_uniformFun_iff_pi cofinite (fun _ ↦ 0)).mpr hpoint
  have hunif := UniformFun.tendsto_iff_tendstoUniformly.mp hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (by positivity)
  filter_upwards [hev] with i hi
  have hn : ‖(lp.evalCLM 𝕜 F p i).comp
      (K.comp (lp.singleContinuousLinearMap 𝕜 E p i))‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hm : K (lp.single p i x) ∈ C := by
      apply hKC
      refine ⟨lp.single p i x, ?_, rfl⟩
      simp [mem_closedBall, dist_zero_right, lp.norm_single hp0, hx]
    have hb := hi ⟨K (lp.single p i x), hm⟩
    change ‖K (lp.single p i x) i‖ ≤ ε / 2
    exact le_of_lt (by simpa [H, dist_zero_left] using hb)
  simpa only [dist_zero_right, norm_norm] using hn.trans_lt (by linarith : ε / 2 < ε)

open Classical in
private theorem norm_decay_top
    (K : lp E ∞ →L[𝕜] lp F ∞) (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ ‖(lp.evalCLM 𝕜 F ∞ i).comp
      (K.comp (lp.singleContinuousLinearMap 𝕜 E ∞ i))‖) cofinite (𝓝 0) := by
  classical
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  suffices hfin : {i : I | ε ≤ ‖(lp.evalCLM 𝕜 F ∞ i).comp
      (K.comp (lp.singleContinuousLinearMap 𝕜 E ∞ i))‖}.Finite by
    simpa only [Filter.eventually_cofinite, dist_zero_right, norm_norm, not_lt] using hfin
  let J := {i : I // ε ≤ ‖(lp.evalCLM 𝕜 F ∞ i).comp
    (K.comp (lp.singleContinuousLinearMap 𝕜 E ∞ i))‖}
  have hw (i : J) : ∃ x : E i.val, ‖x‖ = 1 ∧ ε / 2 < ‖K (lp.single ∞ i.val x)‖ := by
    by_contra! hn
    have hb : ‖(lp.evalCLM 𝕜 F ∞ i.val).comp
        (K.comp (lp.singleContinuousLinearMap 𝕜 E ∞ i.val))‖ ≤ ε / 2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i.val).trans (hn x hx)
    linarith [i.property]
  choose x hx hxy using hw
  let y (i : J) : lp F ∞ := K (lp.single ∞ i.val (x i))
  have hy (i : J) : y i ∈ C := by
    apply hKC
    refine ⟨lp.single ∞ i.val (x i), ?_, rfl⟩
    simp [mem_closedBall, dist_zero_right, lp.norm_single, hx i]
  obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded
    (ε / 8) (by positivity)
  have hchoose (i : J) : ∃ a : c, dist (y i) a < ε / 8 := by
    simpa only [mem_iUnion, mem_ball, exists_prop, Subtype.exists] using hcover (hy i)
  choose a ha using hchoose
  have hfiber (b : c) : {i : J | a i = b}.Finite := by
    by_contra hinf
    have hinfinite : {i : J | a i = b}.Infinite := hinf
    obtain ⟨i, hi⟩ := hinfinite.nonempty
    have hib : dist (y i) b < ε / 8 := by simpa only [mem_ofPred_eq] using hi ▸ ha i
    have hb : ε / 2 - ε / 8 < ‖(b : lp F ∞)‖ := by
      have ht := norm_le_norm_add_norm_sub (b : lp F ∞) (y i)
      rw [← dist_eq_norm, dist_comm] at ht
      have hlow : ε / 2 < ‖y i‖ := hxy i
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (‖K‖ / (ε / 4))
    obtain ⟨s, hs, hsn⟩ := hinfinite.exists_subset_card_eq n
    let v : lp E ∞ := ∑ j ∈ s, lp.single ∞ j.val (x j)
    have hv : ‖v‖ ≤ 1 := by
      apply lp.norm_le_of_forall_le zero_le_one
      intro j
      by_cases hj : ∃ t ∈ s, t.val = j
      · obtain ⟨t, ht, rfl⟩ := hj
        have heq : v t.val = x t := by
          simp only [v, lp.coeFn_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single t]
          · exact lp.single_apply_self _ _ _
          · intro b hb hbt
            exact lp.single_apply_ne _ _ _ (fun h ↦ hbt (Subtype.ext h.symm))
          · exact fun h ↦ (h ht).elim
        rw [heq, hx]
      · have heq : v j = 0 := by
          simp only [v, lp.coeFn_sum, Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro t ht
          exact lp.single_apply_ne _ _ _ (fun h ↦ hj ⟨t, ht, h.symm⟩)
        simp only [heq, norm_zero, zero_le_one]
    have hsum : ‖∑ j ∈ s, y j‖ ≤ ‖K‖ := by
      have heq : ∑ j ∈ s, y j = K v := by simp only [v, map_sum, y]
      rw [heq]
      exact (K.le_opNorm v).trans (by nlinarith [norm_nonneg K])
    have herr : ‖∑ j ∈ s, (y j - (b : lp F ∞))‖ ≤ n * (ε / 8) := by
      calc
        _ ≤ ∑ j ∈ s, ‖y j - (b : lp F ∞)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ s, ε / 8 := Finset.sum_le_sum fun j hj ↦ by
          have hab := ha j
          rw [hs hj] at hab
          exact le_of_lt (by simpa only [dist_eq_norm] using hab)
        _ = n * (ε / 8) := by simp [hsn]
    have hnb : (n : ℝ) * ‖(b : lp F ∞)‖ ≤ ‖K‖ + n * (ε / 8) := by
      have ht := norm_sub_le (∑ j ∈ s, y j) (∑ j ∈ s, (y j - (b : lp F ∞)))
      have heq : (∑ j ∈ s, y j) - (∑ j ∈ s, (y j - (b : lp F ∞))) = n • (b : lp F ∞) := by
        rw [← Finset.sum_sub_distrib]
        simp [hsn]
      rw [heq, ← Nat.cast_smul_eq_nsmul 𝕜, norm_smul] at ht
      simp only [RCLike.norm_natCast] at ht
      exact ht.trans (add_le_add hsum herr)
    have hn' : ‖K‖ < (n : ℝ) * (ε / 4) := (div_lt_iff₀ (by positivity)).mp hn
    have hn0 : 0 < (n : ℝ) := by nlinarith [norm_nonneg K]
    nlinarith
  have : Finite c := hc.to_subtype
  have hu : (Set.univ : Set J).Finite := by
    have hh := Set.finite_iUnion hfiber
    apply hh.subset
    intro j _
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨a j, rfl⟩
  have : Finite J := Set.finite_univ_iff.mp hu
  exact @Set.toFinite I _ this

open Classical in
/-- The norms of the diagonal coordinate compressions of a compact operator tend to zero
along the cofinite filter, including at the infinity exponent and for incomplete fibers. -/
theorem tendsto_norm_compression
    (K : lp E p →L[𝕜] lp F p) (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ ‖(lp.evalCLM 𝕜 F p i).comp
      (K.comp (lp.singleContinuousLinearMap 𝕜 E p i))‖) cofinite (𝓝 0) := by
  by_cases hp : p = ∞
  · subst p
    exact norm_decay_top K hK
  · exact norm_decay_finite hp K hK

end LpCompactCoordinateDecay
