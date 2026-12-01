/- GID: D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels
   generality: G
   mirror-B: D5/B/S3/Arith/DirichletInverse/SchmidtPartitionKernels
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.PiTopology]
   utility: none
   digest: The reciprocal distinct-part partition series becomes the distinct odd-part series after a parity twist. -/

import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset Filter PowerSeries
open scoped Topology PowerSeries.WithPiTopology

namespace D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels

set_option maxHeartbeats 600000

private abbrev PS := PowerSeries ℝ
private noncomputable def z : PS := X

private theorem exp_order (e : ℕ → ℕ) (h : ∀ i, i+1 ≤ e i) :
    Tendsto (fun i => ((e i : ℕ) : ℕ∞)) atTop (𝓝 ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n, ?_⟩
  intro i hi
  exact_mod_cast (show n < e i by have := h i; omega)

private theorem plus_multipliable (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) :
    Multipliable (fun i => 1 + z^(e i)) := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simpa only [z, order_X_pow] using exp_order e he

private theorem minus_multipliable (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) :
    Multipliable (fun i => 1 - z^(e i)) := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simpa only [order_neg, z, order_X_pow] using exp_order e he

private noncomputable def plusKernel (e : ℕ → ℕ) : PS := ∏' i : ℕ, (1 + z^(e i))

private theorem plusKernel_zero (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) :
    coeff 0 (plusKernel e) = 1 := by
  rw [plusKernel, coeff_zero_eq_constantCoeff,
    (plus_multipliable e he).map_tprod constantCoeff (WithPiTopology.continuous_constantCoeff ℝ)]
  have h (i : ℕ) : e i ≠ 0 := by have := he i; omega
  simp [z, h]

private theorem minusKernel_const (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) :
    constantCoeff (∏' i : ℕ, (1 - z^(e i))) = 1 := by
  rw [(minus_multipliable e he).map_tprod constantCoeff (WithPiTopology.continuous_constantCoeff ℝ)]
  have h (i : ℕ) : e i ≠ 0 := by have := he i; omega
  simp [z, h]

private theorem plusKernel_coeff (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) (n : ℕ) :
    HasSum (fun s : Finset ℕ => if n = ∑ i ∈ s, e i then (1:ℝ) else 0)
      (coeff n (plusKernel e)) := by
  have hs : Summable fun s : Finset ℕ => ∏ i ∈ s, z^(e i) := by
    apply WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top
    simpa only [z, order_X_pow] using exp_order e he
  rw [plusKernel, tprod_one_add hs]
  have hc := (WithPiTopology.hasSum_iff_hasSum_coeff (R := ℝ)).1 hs.hasSum n
  simpa only [prod_pow_eq_pow_sum, z, coeff_X_pow] using hc

private theorem plusKernel_nonneg (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) (n : ℕ) :
    0 ≤ coeff n (plusKernel e) := by
  rw [← (plusKernel_coeff e he n).tsum_eq]
  exact tsum_nonneg fun s => by split <;> norm_num

private theorem plusKernel_summable (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i) :
    ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => coeff n (plusKernel e) * r^n) := by
  classical
  intro r hr0 hr1
  let f : ℕ → ℝ := fun i => r^(e i)
  have hfn (i : ℕ) : 0 ≤ f i := pow_nonneg hr0.le _
  have hfs : Summable f := (summable_geometric_of_lt_one hr0.le hr1).of_nonneg_of_le hfn
    (fun i => pow_le_pow_of_le_one hr0.le hr1.le (by specialize he i; omega))
  have hs : Summable (fun s : Finset ℕ => ∏ i ∈ s, f i) := by
    apply summable_of_sum_le (c := Real.exp (∑' i, f i))
      (fun s => prod_nonneg fun i _ => hfn i)
    intro T
    calc
      _ ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ i ∈ s, f i :=
        sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (subset_biUnion_of_mem id hs))
          (fun s _ _ => prod_nonneg fun i _ => hfn i)
      _ = ∏ i ∈ T.biUnion id, (1 + f i) := (prod_one_add _).symm
      _ ≤ Real.exp (∑ i ∈ T.biUnion id, f i) := Real.prod_one_add_le_exp_sum _ hfn
      _ ≤ _ := Real.exp_le_exp.mpr (hfs.sum_le_tsum _ fun i _ => hfn i)
  have hfiber := hs.hasSum.tsum_fiberwise (fun s : Finset ℕ => ∑ i ∈ s, e i)
  refine (hfiber.congr_fun fun n => ?_).summable
  let S : Set (Finset ℕ) := (fun s : Finset ℕ => ∑ i ∈ s, e i) ⁻¹' {n}
  change coeff n (plusKernel e) * r^n = ∑' s : S, ∏ i ∈ s.1, f i
  rw [← (plusKernel_coeff e he n).tsum_eq, ← tsum_mul_right,
    _root_.tsum_subtype S (fun s : Finset ℕ => ∏ i ∈ s, f i)]
  apply tsum_congr
  intro s
  by_cases h : n = ∑ i ∈ s, e i
  · simp [f, S, h, prod_pow_eq_pow_sum]
  · simp [S, h, Ne.symm h]

private theorem plusKernel_coeff_ge_one (e : ℕ → ℕ) (he : ∀ i, i+1 ≤ e i)
    {n : ℕ} {s : Finset ℕ} (hs : ∑ i ∈ s, e i = n) :
    1 ≤ coeff n (plusKernel e) := by
  rw [← (plusKernel_coeff e he n).tsum_eq]
  have h := (plusKernel_coeff e he n).summable.le_tsum s (fun t _ => by split <;> norm_num)
  simpa only [hs, ite_true] using h

noncomputable def partitionQ : PS := plusKernel (fun i => i+1)
noncomputable def oddQ : PS := plusKernel (fun i => 2*i+1)

private theorem rescale_continuous (v : ℝ) : Continuous (rescale v : PS → PS) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_rescale]
  exact (((WithPiTopology.continuous_coeff ℝ n).const_mul (v^n)).continuousAt)

private theorem rescale_oddQ :
    rescale (-1 : ℝ) oddQ = ∏' i : ℕ, (1 - z^(2*i+1)) := by
  rw [oddQ, plusKernel, (plus_multipliable (fun i => 2*i+1) (by omega)).map_tprod
    (rescale (-1 : ℝ)) (rescale_continuous _)]
  apply tprod_congr
  intro i
  rw [map_add, map_one, map_pow, z, rescale_neg_one_X, neg_pow]
  have h : (-1 : PS)^(2*i+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h, neg_one_mul, sub_eq_add_neg]

private theorem even_times_odd_complement :
    plusKernel (fun i => 2*(i+1)) * (∏' i : ℕ, (1 - z^(4*i+2))) = 1 := by
  let u : PS := ∏' i : ℕ, (1 - z^(2*(i+1)))
  let v : PS := ∏' i : ℕ, (1 - z^(4*(i+1)))
  let o : PS := ∏' i : ℕ, (1 - z^(4*i+2))
  have hconst : constantCoeff u = 1 :=
    minusKernel_const (fun i => 2*(i+1)) (by omega)
  have hinv : u * (∑' k : ℕ, (1-u)^k) = 1 := by
    have h0 : constantCoeff (1-u) = 0 := by simp [hconst]
    simpa only [sub_sub_cancel] using
      WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero h0
  have huv : u * plusKernel (fun i => 2*(i+1)) = v := by
    unfold u plusKernel v
    rw [← (minus_multipliable (fun i => 2*(i+1)) (by omega)).tprod_mul
      (plus_multipliable (fun i => 2*(i+1)) (by omega))]
    apply tprod_congr
    intro i
    rw [show 4*(i+1) = 2*(i+1)*2 by omega, pow_mul]
    ring
  have huvO : v * o = u := by
    let F : ℕ → PS := fun i => 1 - z^(2*i)
    -- The zero-index factor is padded with one to preserve the positive-index split.
    let G : ℕ → PS := fun j => if j=0 then 1 else F j
    have hGodd : (fun j : ℕ => G (2*j+1)) = (fun j => 1 - z^(4*j+2)) := by
      funext j
      simp [G, F, show 2*(2*j+1) = 4*j+2 by omega]
    have hGe : (fun j : ℕ => G (2*(j+1))) = (fun j => 1 - z^(4*(j+1))) := by
      funext j
      simp [G, F, show 2*(2*(j+1)) = 4*(j+1) by omega]
    have hG : (fun j : ℕ => G (j+1)) = (fun j => 1 - z^(2*(j+1))) := by
      funext j
      simp [G, F]
    have he : Multipliable (fun j => G (2*j+1)) := hGodd.symm ▸ minus_multipliable (fun i => 4*i+2) (by omega)
    have hv : Multipliable (fun j => G (2*(j+1))) := hGe.symm ▸ minus_multipliable (fun i => 4*(i+1)) (by omega)
    have hh : Multipliable (fun j => G (j+1)) := hG.symm ▸ minus_multipliable (fun i => 2*(i+1)) (by omega)
    have hv' : Multipliable (fun j : ℕ => G (2*j)) := hv.comp_nat_add
    have h := tprod_even_mul_odd (f := G) hv' he
    have hG0 : G 0 = 1 := by simp [G]
    have he0 : (∏' j : ℕ, G (2*j)) = v := by
      calc
        _ = G (2*0) * ∏' j : ℕ, G (2*(j+1)) :=
          tprod_eq_zero_mul' (f := fun j : ℕ => G (2*j)) hv
        _ = v := by rw [mul_zero, hG0, hGe, one_mul]
    have ha0 : (∏' j : ℕ, G j) = u := by
      calc
        _ = G 0 * ∏' j : ℕ, G (j+1) := tprod_eq_zero_mul' (f := G) hh
        _ = u := by rw [hG0, hG, one_mul]
    calc
      v * o = (∏' j : ℕ, G (2*j)) * (∏' j : ℕ, G (2*j+1)) := by rw [he0, hGodd]
      _ = (∏' j : ℕ, G j) := h
      _ = u := ha0
  let w : PS := ∑' k : ℕ, (1-u)^k
  have hw : w*u = 1 := (mul_comm _ _).trans hinv
  let A := plusKernel (fun i => 2*(i+1))
  have h : u * (A * o) = u := by
    rw [← mul_assoc]
    change (u * plusKernel (fun i => 2*(i+1))) * o = u
    exact (congrArg (· * o) huv).trans huvO
  change A * o = 1
  calc
    A * o = 1 * (A * o) := (one_mul _).symm
    _ = (w*u) * (A * o) := congrArg (· * (A*o)) hw.symm
    _ = w * (u * (A * o)) := mul_assoc _ _ _
    _ = w * u := congrArg (w * ·) h
    _ = 1 := hw

private theorem partition_reciprocal :
    partitionQ * rescale (-1 : ℝ) oddQ = 1 := by
  rw [rescale_oddQ]
  let A := plusKernel (fun i => 2*(i+1))
  let B := oddQ
  let C : PS := ∏' i : ℕ, (1 - z^(2*i+1))
  let E : PS := ∏' i : ℕ, (1 - z^(4*i+2))
  have hab : partitionQ = B * A := by
    let F : ℕ → PS := fun j => 1 + z^(j+1)
    have he : Multipliable (fun j => F (2*j)) :=
      plus_multipliable (fun i => 2*i+1) (by omega)
    have heq : (fun j : ℕ => F (2*j+1)) = (fun j : ℕ => 1 + z^(2*(j+1))) := by
      funext j
      dsimp [F]
      rw [show 2*j+1+1 = 2*(j+1) by omega]
    have ho : Multipliable (fun j : ℕ => F (2*j+1)) :=
      heq.symm ▸ plus_multipliable (fun i => 2*(i+1)) (by omega)
    have h := tprod_even_mul_odd (f := F) he ho
    rw [heq] at h
    exact h.symm
  have hbc : B * C = E := by
    unfold B C E oddQ plusKernel
    rw [← (plus_multipliable (fun i => 2*i+1) (by omega)).tprod_mul
      (minus_multipliable (fun i => 2*i+1) (by omega))]
    apply tprod_congr
    intro i
    rw [show 4*i+2 = (2*i+1)*2 by omega, pow_mul]
    ring
  calc
    partitionQ * C = A * (B*C) := by rw [hab]; ac_rfl
    _ = 1 := by rw [hbc]; exact even_times_odd_complement

noncomputable def q (n : ℕ) : ℝ := coeff n partitionQ
/-- Coefficients of the Cauchy inverse, as verified by partition_reciprocal. -/
noncomputable def qStar (n : ℕ) : ℝ := coeff n (rescale (-1 : ℝ) oddQ)

private theorem reciprocal_ge_one (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ (-1 : ℝ)^n * qStar n := by
  have hq : 1 ≤ coeff n oddQ := by
    by_cases hodd : n % 2 = 1
    · apply plusKernel_coeff_ge_one (fun i => 2*i+1) (by omega) (s := {n/2})
      simp only [sum_singleton]
      omega
    · let i := (n-2)/2
      have hi : 0 ≠ i := by dsimp [i]; omega
      apply plusKernel_coeff_ge_one (fun i => 2*i+1) (by omega) (s := {0,i})
      rw [sum_insert (by simpa using hi), sum_singleton]
      dsimp [i]
      omega
  rw [qStar, coeff_rescale, ← mul_assoc, ← mul_pow]
  simpa using hq

/-- The distinct-part kernel and its reciprocal twisted by parity have
nonnegative coefficients and absolutely convergent evaluations inside the unit radius. -/
theorem kernel_properties :
    partitionQ * rescale (-1 : ℝ) oddQ = 1 ∧
    (∀ n ≥ 3, 1 ≤ (-1 : ℝ)^n * qStar n) ∧
    (∀ n, (-1 : ℝ)^n * qStar n = coeff n oddQ) ∧
    q 0 = 1 ∧ coeff 0 oddQ = 1 ∧
    (∀ n, 0 ≤ q n) ∧ (∀ n, 0 ≤ coeff n oddQ) ∧
    (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => q n * r^n)) ∧
    (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => coeff n oddQ * r^n)) := by
  refine ⟨partition_reciprocal, reciprocal_ge_one, ?_,
    plusKernel_zero _ (by omega), plusKernel_zero _ (by omega),
    plusKernel_nonneg _ (by omega), plusKernel_nonneg _ (by omega), ?_, ?_⟩
  · intro n
    rw [qStar, coeff_rescale, ← mul_assoc, ← mul_pow]
    norm_num
  · exact plusKernel_summable _ (by omega)
  · exact plusKernel_summable _ (by omega)

end D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
