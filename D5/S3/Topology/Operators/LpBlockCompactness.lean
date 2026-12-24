/- GID: D5/S3/Topology/Operators/LpBlockCompactness
   generality: G
   mirror-B: D5/B/S3/Topology/Operators/LpBlockCompactness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compact block operators are characterized by compact blocks and cofinite norm decay. -/

module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Analysis.RCLike.Basic

/-!
# Compact block operators on arbitrary `lp` sums

Finite coordinate truncations are sums of compact operators, without any finite-rank
assumption. The argument uses coordinate norms and remains valid at the infinity exponent.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal lp

namespace LpBlockCompactness

universe u v w z
variable {I : Type u} {𝕜 : Type v} [RCLike 𝕜]
  {E : I → Type w} {F : I → Type z}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem norm_decay (T : ∀ i, E i →L[𝕜] F i) {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    (h : IsCompactOperator (lp.mapCLM p T hK hTK)) :
    Tendsto (fun i ↦ ‖T i‖) cofinite (𝓝 0) := by
  classical
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  let S := lp.mapCLM p T hK hTK
  obtain ⟨C, hC, hSC⟩ := h.image_closedBall_subset_compact
    (f := S.toLinearMap) 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  suffices hfin : {i : I | ε ≤ ‖T i‖}.Finite by
    simpa only [Filter.eventually_cofinite, dist_zero_right, norm_norm, not_lt] using hfin
  let J := {i : I // ε ≤ ‖T i‖}
  have hw (i : J) : ∃ x : E i.val, ‖x‖ = 1 ∧ ε / 2 < ‖T i.val x‖ := by
    by_contra! hn
    have hn' : ‖T i.val‖ ≤ ε / 2 :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hn
    linarith [i.property]
  choose x hx hTx using hw
  let y (i : J) : lp F p := S (lp.single p i.val (x i))
  have hy (i : J) : y i ∈ C := by
    apply hSC
    refine ⟨lp.single p i.val (x i), ?_, rfl⟩
    simp [mem_closedBall, dist_zero_right, lp.norm_single hp, hx i]
  obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded
    (ε / 4) (by positivity)
  have hchoose (i : J) : ∃ a : c, dist (y i) a < ε / 4 := by
    have := hcover (hy i)
    simpa only [mem_iUnion, mem_ball, exists_prop, Subtype.exists] using this
  choose a ha using hchoose
  have hai : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hv : i.val ≠ j.val := fun heq ↦ hne (Subtype.ext heq)
    have hlow : ε / 2 < dist (y i) (y j) := by
      have hb := lp.norm_apply_le_norm hp.ne' (y i - y j) i.val
      have heq : (y i - y j) i.val = T i.val (x i) := by
        change T i.val (lp.single p i.val (x i) i.val) -
          T i.val (lp.single p j.val (x j) i.val) = T i.val (x i)
        rw [lp.single_apply_self, lp.single_apply_ne p j.val (x j) hv]
        simp only [map_zero, sub_zero]
      rw [heq] at hb
      exact (hTx i).trans_le (by simpa only [dist_eq_norm] using hb)
    have hu := dist_triangle (y i) (a i) (y j)
    have hj : dist (a i : lp F p) (y j) < ε / 4 := by
      simpa only [hij, dist_comm] using ha j
    linarith [ha i]
  have : Finite c := hc.to_subtype
  exact @Set.toFinite I {i : I | ε ≤ ‖T i‖} (Finite.of_injective a hai)

/-- The coordinate assembly is compact exactly when every block is compact and the
block operator norms tend to zero along the cofinite filter. -/
theorem isCompactOperator_mapCLM_iff [∀ i, CompleteSpace (F i)]
    (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) :
    IsCompactOperator (lp.mapCLM p T hK hTK) ↔
      (∀ i, IsCompactOperator (T i)) ∧
        Tendsto (fun i ↦ ‖T i‖) cofinite (𝓝 0) := by
  classical
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  let S := lp.mapCLM p T hK hTK
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, norm_decay T hK hTK h⟩
    have hc := (h.comp_clm (lp.singleContinuousLinearMap 𝕜 E p i)).clm_comp
      (lp.evalCLM 𝕜 F p i)
    have heq : (lp.evalCLM 𝕜 F p i) ∘ S ∘
        (lp.singleContinuousLinearMap 𝕜 E p i) = T i := by
      funext x
      change T i (lp.single p i x i) = T i x
      rw [lp.single_apply_self]
    rwa [← heq]
  · rintro ⟨hblocks, hdecay⟩
    let A (s : Finset I) : lp E p →L[𝕜] lp F p :=
      ∑ i ∈ s, (lp.singleContinuousLinearMap 𝕜 F p i).comp
        ((T i).comp (lp.evalCLM 𝕜 E p i))
    have hcompact (s : Finset I) : IsCompactOperator (A s) := by
      induction s using Finset.induction_on with
      | empty => simpa [A] using (isCompactOperator_zero :
          IsCompactOperator (0 : lp E p → lp F p))
      | @insert i s hi hs =>
        have hb := ((hblocks i).comp_clm (lp.evalCLM 𝕜 E p i)).clm_comp
          (lp.singleContinuousLinearMap 𝕜 F p i)
        simpa [A, Finset.sum_insert hi, ContinuousLinearMap.toLinearMap_add,
          ContinuousLinearMap.coe_comp] using hb.add hs
    have hcoord (s : Finset I) (x : lp E p) (i : I) :
        A s x i = if i ∈ s then T i (x i) else 0 := by
      have heval (j : I) : (lp.evalCLM 𝕜 E p j) x = x j := rfl
      simp only [A, sum_apply, ContinuousLinearMap.comp_apply,
        heval, lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply,
        lp.coeFn_single, Finset.sum_pi_single]
    have hlim : Tendsto A atTop (𝓝 S) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ i in cofinite, ‖T i‖ < ε / 2 := by
        have := (Metric.tendsto_nhds.mp hdecay) (ε / 2) (by positivity)
        simpa only [dist_zero_right, norm_norm] using this
      have hfin : {i : I | ¬ ‖T i‖ < ε / 2}.Finite :=
        Filter.eventually_cofinite.mp hev
      filter_upwards [eventually_finset_atTop_subset hfin.toFinset] with s hs
      have htail (i : I) (hi : i ∉ s) : ‖T i‖ ≤ ε / 2 := by
        by_contra hn
        have : i ∈ hfin.toFinset := by simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]; linarith
        exact hi (hs this)
      have herr : ‖A s - S‖ ≤ ε / 2 := by
        let R (i : I) : E i →L[𝕜] F i := if i ∈ s then 0 else -T i
        have hR (i : I) : ‖R i‖ ≤ ε / 2 := by
          by_cases hi : i ∈ s
          · simpa only [R, ite_eq_left hi, norm_zero] using (show 0 ≤ ε / 2 by positivity)
          · simpa [R, hi] using htail i hi
        have heq : A s - S = lp.mapCLM p R (by positivity) hR := by
          ext x i
          change A s x i - T i (x i) = R i (x i)
          rw [hcoord]
          by_cases hi : i ∈ s
          · simp only [R, ite_eq_left hi, zero_apply, sub_self]
          · simp only [R, ite_eq_right hi, neg_apply, zero_sub]
        rw [heq]
        exact lp.norm_mapCLM_le p R (by positivity) hR
      have hd : dist (A s) S ≤ ε / 2 := by
        simpa only [dist_eq_norm] using herr
      exact hd.trans_lt (by linarith)
    exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hcompact)

end LpBlockCompactness
