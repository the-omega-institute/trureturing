/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.BoxIntegral.UnitPartition]
   utility: none
   digest: Control a fourth squared gap rate at finite inverse cutoff scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail

/-! # Four moving squared gaps at the inverse cutoff scale -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail

open Filter Finset MeasureTheory Set
open scoped Topology Pointwise
open NymanFiniteGapMovingDepth
open NymanThreeGapSplitting (rate envelope homogeneous_triple_le critical_mass_from_gap_asymptotic)
open NymanTwoGapFixedTail (remainder_cons_sum remainder_zero_le_one remainder_cons_bound)
open NymanCriticalPairing (positiveRemainder_perm positiveRemainder_scale binomialWeight
  binomialWeight_one_le shifted_binomial_power_limit normalizedRemainder_limit_and_bound)
open NymanHigherGapCorrections (higherRemainderMass)
open NymanApproachingTail (approachingTripleGapVector)

/-- The coordinate simplex with the fourth barycentric coordinate implicit. -/
def tetrahedron : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Exponential of the affine interpolation of the four splitting exponents. -/
noncomputable def tetrahedronExp (α β γ δ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (x 0 * α + x 1 * β + x 2 * γ + (1 - (x 0 + x 1 + x 2)) * δ)

private theorem tetrahedron_closed : IsClosed tetrahedron := by
  apply IsClosed.inter
  · have h : ({x : Fin 3 → ℝ | ∀ i, 0 ≤ x i}) = ⋂ i : Fin 3, {x | 0 ≤ x i} := by
      ext x
      simp
    change IsClosed {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i}
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le
      (continuous_finsetSum _ fun i _ => continuous_apply (A := fun _ : Fin 3 => ℝ) i) continuous_const

private theorem tetrahedron_convex : Convex ℝ tetrahedron := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i)), ?_⟩
  change ∑ i : Fin 3, (a * x i + b * y i) ≤ 1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
      (mul_le_mul_of_nonneg_left hy₁ hb)
    _ = 1 := by simpa using hab

private theorem tetrahedron_bounded : Bornology.IsBounded tetrahedron := by
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := fun _ => 1)).isBounded.subset ?_
  intro x hx
  exact ⟨hx.1, fun i => (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2⟩

private theorem homogeneous_cons (r : ℝ) (rates : List ℝ) (n : ℕ) :
    positiveRemainder (r :: rates) n 0 =
      ∑ i ∈ range (n + 1), r ^ i * positiveRemainder rates (n - i) 0 := by
  rw [remainder_cons_sum, sum_range_succ]
  simp [positiveRemainder.eq_1, reciprocalProduct]

private theorem homogeneous_four (r t z w : ℝ) (n : ℕ) :
    positiveRemainder [r, t, z, w] n 0 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
        ∑ h ∈ range (n - i - j + 1), r ^ i * t ^ j * z ^ h * w ^ (n - i - j - h) := by
  rw [homogeneous_cons]
  simp only [homogeneous_cons t [z, w], homogeneous_cons z [w],
    NymanTwoGapSplitting.singleton, zero_mul, add_zero,
    inv_one, mul_one, mul_sum, mul_assoc]

private abbrev GridIndex (k : ℕ) :=
  Σ i : Fin (k + 1), Σ j : Fin (k - i.val + 1), Fin (k - i.val - j.val + 1)

private abbrev tetrahedronLattice (k : ℕ) : Set (Fin 3 → ℝ) :=
  tetrahedron ∩ ((k : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))) :
    Set (Fin 3 → ℝ))

private noncomputable def gridPoint {k : ℕ} [NeZero k] (w : GridIndex k) : tetrahedronLattice k := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  rcases w with ⟨i, j, h⟩
  have hsum : i.val + j.val + h.val ≤ k := by
    have := i.isLt
    have := j.isLt
    have := h.isLt
    omega
  have hsum' : (i.val : ℝ) + (j.val : ℝ) + (h.val : ℝ) ≤ k := by exact_mod_cast hsum
  refine ⟨![(i.val : ℝ) / k, (j.val : ℝ) / k, (h.val : ℝ) / k], ⟨?_, ?_⟩⟩
  · constructor
    · intro a
      fin_cases a
      · change 0 ≤ (i.val : ℝ) / k
        positivity
      · change 0 ≤ (j.val : ℝ) / k
        positivity
      · change 0 ≤ (h.val : ℝ) / k
        positivity
    · rw [Fin.sum_univ_three]
      change (i.val : ℝ) / k + (j.val : ℝ) / k + (h.val : ℝ) / k ≤ 1
      rwa [← add_div, ← add_div, div_le_one hk]
  · refine BoxIntegral.unitPartition.mem_smul_span_iff.mpr ?_
    intro a
    fin_cases a
    · refine ⟨(i.val : ℤ), ?_⟩
      change (i.val : ℝ) = ↑k * ((i.val : ℝ) / k)
      field_simp
    · refine ⟨(j.val : ℤ), ?_⟩
      change (j.val : ℝ) = ↑k * ((j.val : ℝ) / k)
      field_simp
    · refine ⟨(h.val : ℤ), ?_⟩
      change (h.val : ℝ) = ↑k * ((h.val : ℝ) / k)
      field_simp

private theorem gridPoint_injective {k : ℕ} [NeZero k] : Function.Injective (@gridPoint k _) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  rintro ⟨i, j, h⟩ ⟨i', j', h'⟩ heq
  have hcoord (a : Fin 3) := congrFun (congrArg Subtype.val heq) a
  have hi : i = i' := by
    have hzero := hcoord 0
    change (i.val : ℝ) / k = (i'.val : ℝ) / k at hzero
    apply Fin.ext
    exact_mod_cast (div_left_inj' hk).mp hzero
  subst i'
  have hj : j = j' := by
    have hone := hcoord 1
    change (j.val : ℝ) / k = (j'.val : ℝ) / k at hone
    apply Fin.ext
    exact_mod_cast (div_left_inj' hk).mp hone
  subst j'
  have hh : h = h' := by
    have htwo := hcoord 2
    change (h.val : ℝ) / k = (h'.val : ℝ) / k at htwo
    apply Fin.ext
    exact_mod_cast (div_left_inj' hk).mp htwo
  subst h'
  rfl

private theorem gridPoint_surjective {k : ℕ} [NeZero k] : Function.Surjective (@gridPoint k _) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  intro w
  obtain ⟨hw, hws⟩ := w.property.1
  obtain ⟨u, hu⟩ := BoxIntegral.unitPartition.mem_smul_span_iff.mp w.property.2 0
  obtain ⟨v, hv⟩ := BoxIntegral.unitPartition.mem_smul_span_iff.mp w.property.2 1
  obtain ⟨t, ht⟩ := BoxIntegral.unitPartition.mem_smul_span_iff.mp w.property.2 2
  change (u : ℝ) = (k : ℝ) * w.val 0 at hu
  change (v : ℝ) = (k : ℝ) * w.val 1 at hv
  change (t : ℝ) = (k : ℝ) * w.val 2 at ht
  have hnat (z : ℤ) (a : Fin 3) (hz : (z : ℝ) = (k : ℝ) * w.val a) :
      (z.toNat : ℝ) = (k : ℝ) * w.val a := by
    have hz₀ : 0 ≤ z := by exact_mod_cast (hz ▸ mul_nonneg hk.le (hw a))
    exact (show (z.toNat : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz₀).trans hz
  have hu' := hnat u 0 hu
  have hv' := hnat v 1 hv
  have ht' := hnat t 2 ht
  have hsum : u.toNat + v.toNat + t.toNat ≤ k := by
    have hsum' : (u.toNat : ℝ) + v.toNat + t.toNat ≤ (k : ℝ) := by
      rw [hu', hv', ht', ← mul_add, ← mul_add]
      rw [Fin.sum_univ_three] at hws
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hws hk.le
    exact_mod_cast hsum'
  refine ⟨⟨⟨u.toNat, by omega⟩, ⟨v.toNat, by change v.toNat < k - u.toNat + 1; omega⟩,
    ⟨t.toNat, by change t.toNat < k - u.toNat - v.toNat + 1; omega⟩⟩, ?_⟩
  apply Subtype.ext
  funext a
  fin_cases a
  · change (u.toNat : ℝ) / k = w.val 0
    rw [div_eq_iff hk.ne']
    simpa only [mul_comm] using hu'
  · change (v.toNat : ℝ) / k = w.val 1
    rw [div_eq_iff hk.ne']
    simpa only [mul_comm] using hv'
  · change (t.toNat : ℝ) / k = w.val 2
    rw [div_eq_iff hk.ne']
    simpa only [mul_comm] using ht'

private noncomputable def gridEquiv (k : ℕ) [NeZero k] : GridIndex k ≃ tetrahedronLattice k :=
  Equiv.ofBijective gridPoint ⟨gridPoint_injective, gridPoint_surjective⟩

private theorem tsum_tetrahedronExp_eq (α β γ δ : ℝ) {k : ℕ} [NeZero k] :
    (∑' x : tetrahedronLattice k, tetrahedronExp α β γ δ x.val) =
      positiveRemainder [rate α k, rate β k, rate γ k, rate δ k] k 0 := by
  classical
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  rw [← (gridEquiv k).tsum_eq, tsum_fintype, Fintype.sum_sigma, homogeneous_four,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro h _
  have hi : i.val ≤ k := by have := i.isLt; omega
  have hj : j.val ≤ k - i.val := by have := j.isLt; omega
  have hh : h.val ≤ k - i.val - j.val := by have := h.isLt; omega
  change Real.exp ((i.val : ℝ) / k * α + (j.val : ℝ) / k * β + (h.val : ℝ) / k * γ +
      (1 - ((i.val : ℝ) / k + (j.val : ℝ) / k + (h.val : ℝ) / k)) * δ) = _
  simp only [rate, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hh, Nat.cast_sub hj,
    Nat.cast_sub hi]
  apply congrArg Real.exp
  field_simp
  ring

private theorem homogeneous_limit (α β γ δ : ℝ) :
    Tendsto (fun k : ℕ => positiveRemainder [rate α k, rate β k, rate γ k, rate δ k] k 0 /
      (k : ℝ) ^ 3) atTop (𝓝 (∫ x in tetrahedron, tetrahedronExp α β γ δ x)) := by
  have hc : Continuous (tetrahedronExp α β γ δ) := by unfold tetrahedronExp; fun_prop
  have h := tendsto_tsum_div_pow_atTop_integral tetrahedron (tetrahedronExp α β γ δ)
    hc tetrahedron_bounded tetrahedron_closed.measurableSet
    (tetrahedron_convex.addHaar_frontier volume)
  simp only [Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : NeZero k := ⟨hk.ne'⟩
  rw [tsum_tetrahedronExp_eq]

private theorem one_le_envelope (α β γ : ℝ) : 1 ≤ envelope α β γ :=
  Real.one_le_exp ((abs_nonneg α).trans (le_max_left ..))

private theorem remainder_le_zero (rates : List ℝ) (hn : ∀ x ∈ rates, 0 ≤ x)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : positiveRemainder rates n s ≤ positiveRemainder rates n 0 := by
  apply sub_nonneg.mp
  rw [positiveRemainder_difference rates hn s hs]
  exact mul_nonneg hs (positiveRemainder_nonneg rates hn s hs _)

private theorem triple_nonneg (α β γ : ℝ) (k : ℕ) :
    ∀ x ∈ [rate α k, rate β k, rate γ k], 0 ≤ x := by simp [rate, Real.exp_nonneg]

private theorem four_nonneg (α β γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∀ x ∈ [r, rate α k, rate β k, rate γ k], 0 ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hr
  · exact triple_nonneg α β γ k x hx

private theorem four_bound (α β γ : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s)
    {k n : ℕ} (hn : n ≤ k) :
    positiveRemainder [r, rate α k, rate β k, rate γ k] n s ≤
      envelope α β γ * ((k : ℝ) + 1) ^ 3 := by
  refine (remainder_le_zero _ (four_nonneg α β γ hr k) s hs n).trans ?_
  rw [homogeneous_cons]
  have hE := zero_le_one.trans (one_le_envelope α β γ)
  calc
    _ ≤ ∑ j ∈ range (n + 1), ((k : ℝ) + 1) ^ 2 * envelope α β γ := by
      apply sum_le_sum
      intro j hj
      have hB := homogeneous_triple_le α β γ (show n - j ≤ k by omega)
      calc
        _ ≤ positiveRemainder [rate α k, rate β k, rate γ k] (n - j) 0 :=
          mul_le_of_le_one_left (positiveRemainder_nonneg _ (triple_nonneg α β γ k) 0 le_rfl _)
            (pow_le_one₀ hr hr')
        _ ≤ _ := hB.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) hE)
    _ = ((n : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 * envelope α β γ) := by simp
    _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 * envelope α β γ) := by
      gcongr
    _ = _ := by ring

private theorem power_comparison {r ρ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {j k : ℕ} (hj : j ≤ k) :
    |r ^ j - ρ ^ j| ≤ |(k : ℝ) * (r - ρ)| := by
  calc
    _ ≤ |r - ρ| * j * max |r| |ρ| ^ (j - 1) := abs_pow_sub_pow_le r ρ j
    _ ≤ |r - ρ| * j := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by simpa [abs_of_nonneg hr, abs_of_nonneg hρ] using ⟨hr', hρ'⟩))
    _ ≤ |r - ρ| * k := by gcongr
    _ = _ := by
      rw [abs_mul (k : ℝ), abs_of_nonneg (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k), mul_comm]

private theorem homogeneous_comparison (α β γ : ℝ) {r ρ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (k : ℕ) :
    |positiveRemainder [r, rate α k, rate β k, rate γ k] k 0 -
      positiveRemainder [ρ, rate α k, rate β k, rate γ k] k 0| / ((k : ℝ) + 1) ^ 3 ≤
      |(k : ℝ) * (r - ρ)| * envelope α β γ := by
  rw [homogeneous_cons, homogeneous_cons ρ, ← sum_sub_distrib]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ j ∈ range (k + 1),
        |(r ^ j - ρ ^ j) * positiveRemainder [rate α k, rate β k, rate γ k] (k - j) 0| := by
      simp only [sub_mul]
      exact abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range (k + 1),
        |(k : ℝ) * (r - ρ)| * (((k : ℝ) + 1) ^ 2 * envelope α β γ) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (positiveRemainder_nonneg _ (triple_nonneg α β γ k) 0 le_rfl _)]
      have hB := homogeneous_triple_le α β γ (Nat.sub_le k j)
      refine mul_le_mul (power_comparison hr hr' hρ hρ' (by have := mem_range.mp hj; omega))
        (hB.trans ?_) (positiveRemainder_nonneg _ (triple_nonneg α β γ k) 0 le_rfl _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by gcongr; exact Nat.sub_le k j)
        (zero_le_one.trans (one_le_envelope ..))
    _ = _ := by simp; ring

private theorem cutoff_ratio : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  refine h'.congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem scaled_rate_difference {lam : ℝ} (r : ℕ → ℝ)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) :
    Tendsto (fun k : ℕ => (k : ℝ) * (r k - rate (-lam) k)) atTop (𝓝 0) := by
  have h := (NymanTwoGapSplitting.exp_rate_delta 1 0 (-lam)).sub hscale
  simp only [sub_neg_eq_add, zero_add, one_mul, sub_self] at h
  refine h.congr fun k => ?_
  simp only [rate, zero_div, Real.exp_zero]
  ring

private theorem fourth_rate_limit {lam : ℝ} (r : ℕ → ℝ)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) :
    Tendsto r atTop (𝓝 1) := by
  have h := (scaled_rate_difference r hscale).mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [mul_zero] at h
  have he := NymanTwoGapSplitting.rate_tendsto 1 (-lam)
  simp only [one_mul] at he
  have h' := h.add he
  rw [zero_add] at h'
  refine h'.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [rate]
  field_simp
  ring

private theorem moving_homogeneous_limit (α β γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) :
    Tendsto (fun k : ℕ => positiveRemainder [r k, rate α k, rate β k, rate γ k] k 0 /
      ((k : ℝ) + 1) ^ 3) atTop (𝓝 (∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x)) := by
  let f (k : ℕ) := positiveRemainder [r k, rate α k, rate β k, rate γ k] k 0 / ((k : ℝ) + 1) ^ 3
  let g (k : ℕ) := positiveRemainder [rate (-lam) k, rate α k, rate β k, rate γ k] k 0 /
    ((k : ℝ) + 1) ^ 3
  have hlim := (homogeneous_limit α β γ (-lam)).mul (cutoff_ratio.pow 3)
  rw [one_pow, mul_one] at hlim
  have hg : Tendsto g atTop (𝓝 (∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x)) := by
    refine hlim.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
    have hp : [rate α k, rate β k, rate γ k, rate (-lam) k].Perm
        [rate (-lam) k, rate α k, rate β k, rate γ k] := by
      exact List.perm_append_comm (l₁ := [rate α k, rate β k, rate γ k]) (l₂ := [rate (-lam) k])
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    dsimp [g]
    rw [positiveRemainder_perm hp (by simp [rate, Real.exp_nonneg]) 0 le_rfl]
    field_simp
  have hρ' (k : ℕ) : rate (-lam) k ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hlam) (Nat.cast_nonneg _))
  have hB (k : ℕ) : |f k - g k| ≤ |(k : ℝ) * (r k - rate (-lam) k)| * envelope α β γ := by
    dsimp [f, g]
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 3)]
    exact homogeneous_comparison α β γ (hr k) (hr' k) (Real.exp_nonneg _) (hρ' k) k
  have hz : Tendsto (fun k => f k - g k) atTop (𝓝 0) := by
    have ht := ((scaled_rate_difference r hscale).abs).mul_const (envelope α β γ)
    simp only [abs_zero, zero_mul] at ht
    apply squeeze_zero_norm (fun k => ?_) ht
    simpa only [Real.norm_eq_abs] using hB k
  have h := hz.add hg
  rw [zero_add] at h
  exact h.congr fun k => sub_add_cancel (f k) (g k)

private theorem inverse_cutoff : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  exact h.congr fun k => by simp [Function.comp_apply, Nat.cast_add, one_div]

private theorem triple_normalized_zero (α β γ s : ℝ) (hs : 0 ≤ s) (n : ℕ → ℕ)
    (hn : ∀ᶠ k in atTop, n k ≤ k) :
    Tendsto (fun k : ℕ => positiveRemainder [rate α k, rate β k, rate γ k] (n k) s /
      ((k : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
  have h := inverse_cutoff.const_mul (envelope α β γ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg
    (positiveRemainder_nonneg _ (triple_nonneg α β γ k) s hs _) (by positivity)) (hn.mono ?_) h
  intro k hk
  have hE := zero_le_one.trans (one_le_envelope α β γ)
  have hB : positiveRemainder [rate α k, rate β k, rate γ k] (n k) s ≤
      ((k : ℝ) + 1) ^ 2 * envelope α β γ :=
    (remainder_le_zero _ (triple_nonneg α β γ k) s hs (n k)).trans
      ((homogeneous_triple_le α β γ hk).trans (mul_le_mul_of_nonneg_right (by gcongr) hE))
  calc
    _ ≤ (((k : ℝ) + 1) ^ 2 * envelope α β γ) / ((k : ℝ) + 1) ^ 3 :=
      div_le_div_of_nonneg_right hB (by positivity)
    _ = _ := by field_simp

private theorem shifted_moving_homogeneous_limit (α β γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder [r k, rate α k, rate β k, rate γ k] (k - i) 0 /
      ((k : ℝ) + 1) ^ 3) atTop (𝓝 (∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x)) := by
  have hrL := fourth_rate_limit r hscale
  induction i with
  | zero => simpa only [Nat.sub_zero] using moving_homogeneous_limit α β γ hlam r hr hr' hscale
  | succ i ih =>
    have hsmall := triple_normalized_zero α β γ 0 le_rfl (fun k => k - i)
      (Eventually.of_forall fun k => Nat.sub_le k i)
    have h := (ih.sub hsmall).div hrL one_ne_zero
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop i,
      hrL.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with k hk hpos
    have hrec : positiveRemainder [r k, rate α k, rate β k, rate γ k] (k - i) 0 =
        positiveRemainder [rate α k, rate β k, rate γ k] (k - i) 0 +
          r k * positiveRemainder [r k, rate α k, rate β k, rate γ k] (k - (i + 1)) 0 := by
      rw [show k - i = k - (i + 1) + 1 by omega, positiveRemainder.eq_3]
    change (positiveRemainder [r k, rate α k, rate β k, rate γ k] (k - i) 0 /
      ((k : ℝ) + 1) ^ 3 - positiveRemainder [rate α k, rate β k, rate γ k] (k - i) 0 /
      ((k : ℝ) + 1) ^ 3) / r k = _
    rw [hrec]
    field_simp [hpos.ne']
    ring

private theorem moving_four_limit (α β γ s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 ≤ lam)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder [r k, rate α k, rate β k, rate γ k] (k - i) s /
      ((k : ℝ) + 1) ^ 3) atTop
      (𝓝 ((∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x) / (1 + s))) := by
  let I := ∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x
  let rates (k : ℕ) := [rate α k, rate β k, rate γ k]
  have hrL := fourth_rate_limit r hscale
  have hsucc (i : ℕ) : Tendsto (fun k : ℕ => positiveRemainder (r k :: rates k) (k - (i + 1)) s /
      ((k : ℝ) + 1) ^ 3) atTop (𝓝 (I / (1 + s))) := by
    have hsmall := triple_normalized_zero α β γ s hs (fun k => k - (i + 1) + 1)
      ((eventually_gt_atTop i).mono fun k hk => by omega)
    have h := ((shifted_moving_homogeneous_limit α β γ hlam r hr hr' hscale (i + 1)).sub
      (hsmall.const_mul s)).div ((hrL.const_mul s).const_add 1) (by positivity)
    rw [mul_zero, sub_zero, mul_one] at h
    refine h.congr fun k => ?_
    let n := k - (i + 1)
    have hd := positiveRemainder_difference (r k :: rates k) (four_nonneg α β γ (hr k) k) s hs n
    rw [positiveRemainder.eq_3] at hd
    change (positiveRemainder (r k :: rates k) n 0 / ((k : ℝ) + 1) ^ 3 -
        s * (positiveRemainder (rates k) (n + 1) s / ((k : ℝ) + 1) ^ 3)) /
          (1 + s * r k) = positiveRemainder (r k :: rates k) n s / ((k : ℝ) + 1) ^ 3
    have hden : 0 < 1 + s * r k := by have := hr k; positivity
    field_simp [hden.ne']
    linarith
  cases i with
  | succ i => exact hsucc i
  | zero =>
    have hsmall := triple_normalized_zero α β γ s hs id (Eventually.of_forall fun _ => le_rfl)
    have h := hsmall.add (hrL.mul (hsucc 0))
    simp only [one_mul, zero_add] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
    simp only [Nat.sub_zero, id_eq]
    have hrec : positiveRemainder (r k :: rates k) k s = positiveRemainder (rates k) k s +
        r k * positiveRemainder (r k :: rates k) (k - 1) s := by
      rw [show k = k - 1 + 1 by omega, positiveRemainder.eq_3]
      congr 2 <;> omega
    change positiveRemainder (rates k) k s / ((k : ℝ) + 1) ^ 3 +
        r k * (positiveRemainder (r k :: rates k) (k - 1) s / ((k : ℝ) + 1) ^ 3) =
          positiveRemainder (r k :: rates k) k s / ((k : ℝ) + 1) ^ 3
    rw [hrec]
    ring

private theorem fixed_rate_limit {r s M C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (rates : ℕ → List ℝ) (hM : 0 ≤ M)
    (hn : ∀ k x, x ∈ rates k → 0 ≤ x)
    (hb : ∀ k j, j ≤ k → positiveRemainder (rates k) j s ≤ M * ((k : ℝ) + 1) ^ 3)
    (hl : ∀ i : ℕ, Tendsto (fun k : ℕ =>
      positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1) ^ 3) atTop (𝓝 C))
    (i : ℕ) : Tendsto (fun k : ℕ =>
      positiveRemainder (r :: rates k) (k - i) s / ((k : ℝ) + 1) ^ 3)
        atTop (𝓝 (C / (1 - r))) := by
  let W (k : ℕ) := ((k : ℝ) + 1) ^ 3
  let f (k j : ℕ) := if j < k - i then r ^ j * (positiveRemainder (rates k) (k - i - j) s / W k)
    else 0
  have hsum : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr hr'
  have hpoint (j : ℕ) : Tendsto (f · j) atTop (𝓝 (r ^ j * C)) := by
    refine ((hl (i + j)).const_mul (r ^ j)).congr' ?_
    filter_upwards [eventually_gt_atTop (i + j)] with k hk
    have hj : j < k - i := by omega
    simp [f, W, hj, Nat.sub_sub]
  have hdom : ∀ᶠ k : ℕ in atTop, ∀ j, ‖f k j‖ ≤ r ^ j * M := by
    refine Eventually.of_forall fun k j => ?_
    have hk : 0 < W k := by dsimp [W]; positivity
    by_cases hj : j < k - i
    · have hnonneg := positiveRemainder_nonneg (rates k) (hn k) s hs (k - i - j)
      rw [show f k j = _ from ite_eq_left hj, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mpr (hb k _ (by omega))) (pow_nonneg hr j)
    · simp [f, hj, mul_nonneg (pow_nonneg hr j) hM]
  have ht := tendsto_tsum_of_dominated_convergence (hsum.mul_right M) hpoint hdom
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hr'] at ht
  have ht' : Tendsto (fun k : ℕ =>
      (∑ j ∈ range (k - i), r ^ j * positiveRemainder (rates k) (k - i - j) s) / W k)
        atTop (𝓝 (C / (1 - r))) := by
    rw [show (1 - r)⁻¹ * C = C / (1 - r) by ring] at ht
    refine ht.congr fun k => ?_
    rw [tsum_eq_sum (s := range (k - i)) (fun j hj => by
      have hlt : ¬ j < k - i := by simpa only [Finset.mem_range] using hj
      simp [f, hlt])]
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    have hlt : j < k - i := mem_range.mp hj
    simp [f, hlt, mul_div_assoc]
  have hrate (k : ℕ) : ∀ x ∈ r :: rates k, 0 ≤ x := by simpa using And.intro hr (hn k)
  let Z (k : ℕ) := r ^ (k - i) * positiveRemainder (r :: rates k) 0 s
  have hz₀ (k : ℕ) : 0 ≤ Z k :=
    mul_nonneg (pow_nonneg hr _) (positiveRemainder_nonneg _ (hrate k) s hs 0)
  have hz₁ (k : ℕ) : Z k ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ hr hr'.le : r ^ (k - i) ≤ 1)
      (remainder_zero_le_one _ _ (hrate k) hs)
      (positiveRemainder_nonneg _ (hrate k) s hs 0) zero_le_one
  have hInv := inverse_cutoff.pow 3
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hInv
  have hZ : Tendsto (fun k => Z k / W k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (hz₀ k) (by dsimp [W]; positivity)) (fun k => ?_) hInv
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (hz₁ k) (by dsimp [W]; positivity)
  have h := ht'.add hZ
  rw [add_zero] at h
  refine h.congr fun k => ?_
  rw [remainder_cons_sum, add_div]

private theorem fixed_tail_limit_bound (α β γ s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 ≤ lam)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam))
    (tail : List ℝ) (ht : ∀ x ∈ tail, 0 ≤ x ∧ x < 1) :
    let P := reciprocalProduct tail (-1)
    let rates (k : ℕ) := tail ++ [r k, rate α k, rate β k, rate γ k]
    (∀ i : ℕ, Tendsto (fun k : ℕ => positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1) ^ 3)
      atTop (𝓝 ((∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x) * P / (1 + s)))) ∧
    1 ≤ P ∧ ∀ k j, j ≤ k →
      positiveRemainder (rates k) j s ≤ envelope α β γ * P * ((k : ℝ) + 1) ^ 3 := by
  let I := ∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x
  let E := envelope α β γ
  have hE := one_le_envelope α β γ
  induction tail with
  | nil =>
    simp only [List.nil_append, reciprocalProduct, List.map_nil, List.prod_nil, mul_one]
    exact ⟨moving_four_limit α β γ s hs hlam r hr hr' hscale, le_rfl,
      fun k j hj => four_bound α β γ (hr k) (hr' k) hs hj⟩
  | cons t tail ih =>
    obtain ⟨ht₀, ht₁⟩ := ht t (List.mem_cons_self ..)
    obtain ⟨hlim, hP, hB⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    let rates (k : ℕ) := tail ++ [r k, rate α k, rate β k, rate γ k]
    let P := reciprocalProduct tail (-1)
    have hp : reciprocalProduct (t :: tail) (-1) = P / (1 - t) := by
      simp only [reciprocalProduct, List.map_cons, List.prod_cons, neg_mul, one_mul, P]
      rw [div_eq_mul_inv, sub_eq_add_neg, mul_comm]
    have hn (k : ℕ) (x : ℝ) (hx : x ∈ rates k) : 0 ≤ x := by
      rcases List.mem_append.mp hx with h | h
      · exact (ht x (List.mem_cons_of_mem _ h)).1
      · exact four_nonneg α β γ (hr k) k x h
    dsimp only [List.cons_append] at hlim hB ⊢
    rw [hp]
    have hden : 0 < 1 - t := sub_pos.mpr ht₁
    refine ⟨fun i => ?_, (le_div_iff₀ hden).mpr (by linarith), ?_⟩
    · have hh := fixed_rate_limit ht₀ ht₁ hs rates (mul_nonneg (zero_le_one.trans hE)
        (zero_le_one.trans hP)) hn hB hlim i
      convert hh using 2
      change I * (P / (1 - t)) / (1 + s) = I * P / (1 + s) / (1 - t)
      ring
    · intro k j hj
      have hM : 1 ≤ E * P * ((k : ℝ) + 1) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hP)
          (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)))
      have hh := remainder_cons_bound ht₀ ht₁ hs (rates k) (hn k) hM k (hB k) j hj
      convert hh using 1
      change E * (P / (1 - t)) * _ = E * P * _ / (1 - t)
      ring

private theorem finite_scale_normalized_gap {N : ℕ} {v : ℝ} (hv : 0 < v) (α β γ : ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) (s : ℝ) (hs : 0 ≤ s)
    {lam : ℝ} (hlam : 0 ≤ lam) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) :
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let f (k : ℕ) := positiveRemainder
      (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 3)
    Tendsto f atTop (𝓝 ((∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x) * pg / (1 + v * s))) ∧
      ∀ k, 0 ≤ f k ∧ f k ≤ envelope α β γ * pg := by
  let tail := List.ofFn fun j => (q j) ^ 2
  let scaled := tail.map (· / v)
  have hscaled : ∀ x ∈ scaled, 0 ≤ x ∧ x < 1 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hscaleR (k : ℕ) :
      positiveRemainder (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s =
        v ^ k * positiveRemainder (scaled ++ [r k, rate α k, rate β k, rate γ k]) k (v * s) := by
    have hmap : (scaled ++ [r k, rate α k, rate β k, rate γ k]).map (v * ·) =
        tail ++ [v * r k, v * rate α k, v * rate β k, v * rate γ k] := by
      have hcancel (x : ℝ) : v * (x / v) = x := by field_simp [hv.ne']
      simp [scaled, List.map_append, List.map_map, Function.comp_def, hcancel]
    change positiveRemainder (List.ofFn fun j =>
      (NymanThreeGapSplitting.splitTripleGapVector v α β γ
        (Fin.cons (Real.sqrt (v * r k)) q) k j) ^ 2) k s = _
    rw [NymanThreeGapSplitting.splitTripleGapVector_rates hv.le]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Real.sq_sqrt (mul_nonneg hv.le (hr k))]
    have hp : ([v * rate α k, v * rate β k, v * rate γ k] ++ v * r k :: tail).Perm
        (tail ++ [v * r k, v * rate α k, v * rate β k, v * rate γ k]) := by
      exact (List.perm_middle (a := v * r k) (l₁ := [v * rate α k, v * rate β k, v * rate γ k])
        (l₂ := tail)).trans (List.perm_append_comm
          (l₁ := [v * r k, v * rate α k, v * rate β k, v * rate γ k]) (l₂ := tail))
    rw [positiveRemainder_perm hp (by
      intro x hx
      obtain hx | hx := List.mem_append.mp hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact mul_nonneg hv.le (Real.exp_nonneg _)
      · obtain rfl | hx := List.mem_cons.mp hx
        · exact mul_nonneg hv.le (hr k)
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          positivity) s hs k]
    rw [← hmap, positiveRemainder_scale]
  have h := fixed_tail_limit_bound α β γ (v * s) (mul_nonneg hv.le hs) hlam r hr hr' hscale
    scaled hscaled
  have heq (k : ℕ) : positiveRemainder
      (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 3) =
        positiveRemainder (scaled ++ [r k, rate α k, rate β k, rate γ k]) k (v * s) /
          ((k : ℝ) + 1) ^ 3 := by
    rw [hscaleR]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hv.ne')
  have hlim := h.1 0
  simp only [Nat.sub_zero] at hlim
  refine ⟨hlim.congr (fun k => (heq k).symm), ?_⟩
  intro k
  dsimp only
  rw [heq k]
  refine ⟨div_nonneg (positiveRemainder_nonneg _ ?_ _ (mul_nonneg hv.le hs) _) (by positivity),
    (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1) ^ 3)).2 (h.2.2 k k le_rfl)⟩
  intro x hx
  obtain hx | hx := List.mem_append.mp hx
  · exact (hscaled x hx).1
  · exact four_nonneg α β γ (hr k) k x hx

private theorem unit_tetrahedron_integral :
    (∫ x in tetrahedron, tetrahedronExp 0 0 0 0 x) = 1 / 6 := by
  have h := homogeneous_limit 0 0 0 0
  have h₀ := (normalizedRemainder_limit_and_bound (rates := [1, 1, 1, 1]) (tail := [])
    (b := 1) one_pos (by simp) 3 (by simp) 0 le_rfl).1
  simp only [List.map_nil, reciprocalProduct, List.prod_nil, mul_zero, add_zero, div_one,
    one_pow, one_mul] at h₀
  have h₁ := h₀.mul (shifted_binomial_power_limit 3 0)
  norm_num [Nat.factorial_succ] at h₁
  have h₂ : Tendsto (fun k : ℕ => positiveRemainder [1, 1, 1, 1] k 0 / (k : ℝ) ^ 3)
      atTop (𝓝 (1 / 6)) := by
    refine h₁.congr fun k => ?_
    have hb : binomialWeight 3 k ≠ 0 := (zero_lt_one.trans_le (binomialWeight_one_le _ _)).ne'
    field_simp [hb]
  simp only [rate, zero_div, Real.exp_zero] at h
  exact tendsto_nhds_unique h h₂

/-- Uniform probability average on the simplex, represented by normalized coordinate volume. -/
noncomputable def tetrahedronAverage (α β γ δ : ℝ) : ℝ :=
  (∫ x in tetrahedron, tetrahedronExp α β γ δ x) / (volume tetrahedron).toReal

private theorem tetrahedronAverage_eq (α β γ δ : ℝ) :
    tetrahedronAverage α β γ δ = 6 * ∫ x in tetrahedron, tetrahedronExp α β γ δ x := by
  have hv := unit_tetrahedron_integral
  simp only [tetrahedronExp, mul_zero, add_zero, Real.exp_zero, integral_const,
    smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ] at hv
  rw [tetrahedronAverage, hv]
  ring

/-- The finite inverse-cutoff scale for the fourth gap gives a tetrahedral factor in
critical integrated remainder mass. The original triple tie constant excludes that gap. -/
theorem threeGapSplitting_finiteScaleTail_critical_limit (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ u ∈ depthTail, u < b) (α β γ : ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, (q j) ^ 2 < v) (r : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop (𝓝 lam)) :
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * 2)
    Tendsto (fun k : ℕ =>
      higherRemainderMass m k (N + 3) a (approachingTripleGapVector v α β γ r q k) /
      (k : ℝ) ^ (d + 3)) atTop
      (𝓝 (b * C / 3 * tetrahedronAverage α β γ (-lam))) := by
  have hb₀ : 0 ≤ b := depthRates_nonneg m ha b (hdepth.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := lt_of_le_of_ne hb₀ (fun h => by simp [← h] at hcrit)
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hdt' (u : ℝ) (hu : u ∈ depthTail) : 0 ≤ u ∧ u < b :=
    ⟨depthRates_nonneg m ha u (hdepth.mem_iff.mpr (List.mem_append_right _ hu)), hdt u hu⟩
  let n := N + 3
  let p := approachingTripleGapVector v α β γ r q
  let P := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
  let D := reciprocalProduct (depthTail.map (· / b)) (-1)
  let I := ∫ x in tetrahedron, tetrahedronExp α β γ (-lam) x
  let C := (a ^ m)⁻¹ * b ^ (N + 3) * D * P / (Real.sqrt b * (d.factorial : ℝ) * 2)
  let B := (a ^ m)⁻¹ * b ^ (n + 1) * D * (I * P) / Real.sqrt b
  have hm : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * higherRemainderMass m k n a (p k) /
      (binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2)) atTop (𝓝 B) := by
    refine critical_mass_from_gap_asymptotic m n ha hb hcrit d hdepth hdt' p
      (fun k => ((k : ℝ) + 1)⁻¹) (I * P) (envelope α β γ * P) (fun s hs => ?_)
    have heq (k : ℕ) : ((k : ℝ) + 1)⁻¹ * positiveRemainder
          (List.ofFn fun j => (p k j) ^ 2) k s / (v ^ k * ((k : ℝ) + 1) ^ 2) =
        positiveRemainder (List.ofFn fun j => (p k j) ^ 2) k s / (v ^ k * ((k : ℝ) + 1) ^ 3) := by
      field_simp
    have h := finite_scale_normalized_gap hv α β γ q hq s hs hlam r hr hr' hscale
    refine ⟨h.1.congr (fun k => (heq k).symm), fun k => ?_⟩
    dsimp only
    rw [heq k]
    exact h.2 k
  have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at ht
    refine ht.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have h := (hm.mul (shifted_binomial_power_limit d (n + 1))).mul (hratio.pow 3)
  rw [one_pow, mul_one] at h
  have hvalue : B * (d.factorial : ℝ)⁻¹ = b * C / 3 * tetrahedronAverage α β γ (-lam) := by
    rw [tetrahedronAverage_eq]
    dsimp [B, C, n, I]
    rw [pow_succ b (N + 3)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hb0 : binomialWeight d (n + k + 1) ≠ 0 :=
      (zero_lt_one.trans_le (binomialWeight_one_le _ _)).ne'
    change _ = higherRemainderMass m k n a (p k) / (k : ℝ) ^ (d + 3)
    rw [show k + (n + 1) = n + k + 1 by omega, pow_add]
    field_simp [hk0, hb0])

end D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
