/- GID: D5/S3/Weil/ZeroData/CenteredLi/Packet
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Packet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local zero counts and clustered exponential estimates control complete moving Li packets. -/

import D5.S3.Analytic.Oscillation.GaussianSpectrum
import D5.S3.Zeros.Repulsion.SeparatedCauchyGram
import D5.S3.Weil.ZeroData.CenteredLi.Sampling
import D5.S3.Weil.ZeroData.CenteredLi.Angle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section

open scoped BigOperators Classical
open Finset Set MeasureTheory Filter
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Analytic.Oscillation.GaussianSpectrum

namespace D5.S3.Weil.ZeroData.CenteredLi.PacketBounds

lemma mem_cut (S : Spectrum) (T : ℝ) (j : S.index) :
    j ∈ S.cut T ↔ S.gamma j ≤ T := by
  simp only [Spectrum.cut, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

lemma cut_mono (S : Spectrum) {a b : ℝ} (hab : a ≤ b) : S.cut a ⊆ S.cut b := by
  intro j hj
  exact (mem_cut S b j).mpr ((mem_cut S a j).mp hj |>.trans hab)

lemma finite_interval_mass_le (S : Spectrum) (s : Finset S.index)
    {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ j ∈ s, a < S.gamma j ∧ S.gamma j ≤ b) :
    (∑ j ∈ s, (S.mult j : ℝ)) ≤ (S.N b : ℝ) - (S.N a : ℝ) := by
  classical
  have hsub : s ⊆ S.cut b \ S.cut a := by
    intro j hj
    rw [Finset.mem_sdiff, mem_cut, mem_cut]
    exact ⟨(hs j hj).2, not_le.mpr (hs j hj).1⟩
  have hsum : (∑ j ∈ S.cut b \ S.cut a, (S.mult j : ℝ)) +
      (∑ j ∈ S.cut a, (S.mult j : ℝ)) =
      ∑ j ∈ S.cut b, (S.mult j : ℝ) :=
    Finset.sum_sdiff (f := fun j => (S.mult j : ℝ)) (cut_mono S hab)
  have hle : (∑ j ∈ s, (S.mult j : ℝ)) ≤
      ∑ j ∈ S.cut b \ S.cut a, (S.mult j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have ha : (S.N a : ℝ) = ∑ j ∈ S.cut a, (S.mult j : ℝ) := by
    simp only [Spectrum.N, Nat.cast_sum]
  have hb : (S.N b : ℝ) = ∑ j ∈ S.cut b, (S.mult j : ℝ) := by
    simp only [Spectrum.N, Nat.cast_sum]
  rw [ha, hb]
  linarith

def unitBin (H t : ℝ) : ℕ := ⌊t - H⌋₊

def binSlice (S : Spectrum) (s : Finset S.index) (H : ℝ) (k : ℕ) :
    Finset S.index := s.filter (fun j => unitBin H (S.gamma j) = k)

def occupiedBins (S : Spectrum) (s : Finset S.index) (H : ℝ) : Finset ℕ :=
  s.image (fun j => unitBin H (S.gamma j))

def binMass (S : Spectrum) (s : Finset S.index) (H : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ binSlice S s H k, (S.mult j : ℝ)

def binWeight (S : Spectrum) (s : Finset S.index) (H : ℝ)
    (w : S.index → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ binSlice S s H k, w j

lemma unitBin_bounds {H t : ℝ} (ht : H ≤ t) :
    H + (unitBin H t : ℝ) ≤ t ∧ t < H + unitBin H t + 1 := by
  constructor
  · have h := Nat.floor_le (sub_nonneg.mpr ht)
    dsimp [unitBin]
    linarith
  · have h := Nat.lt_floor_add_one (t - H)
    dsimp [unitBin]
    linarith

lemma binWeight_nonneg (S : Spectrum) (s : Finset S.index) (H : ℝ)
    (w : S.index → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (k : ℕ) :
    0 ≤ binWeight S s H w k := by
  apply Finset.sum_nonneg
  intro j hj
  exact hw j (Finset.mem_filter.mp hj).1

lemma unitBin_same_parity_separated {H x y : ℝ}
    (hx : H ≤ x) (hy : H ≤ y)
    (hneq : unitBin H x ≠ unitBin H y)
    (hpar : unitBin H x % 2 = unitBin H y % 2) :
    1 ≤ |x - y| := by
  have hxb := unitBin_bounds hx
  have hyb := unitBin_bounds hy
  have hcases : unitBin H x + 2 ≤ unitBin H y ∨
      unitBin H y + 2 ≤ unitBin H x := by omega
  rcases hcases with hxy | hyx
  · have hc : (unitBin H x : ℝ) + 2 ≤ unitBin H y := by exact_mod_cast hxy
    have h := neg_le_abs (x - y)
    linarith
  · have hc : (unitBin H y : ℝ) + 2 ≤ unitBin H x := by exact_mod_cast hyx
    have h := le_abs_self (x - y)
    linarith

lemma angle_separation_from_derivative (theta : ℝ → ℝ) {H U x y : ℝ}
    (hH : 16 ≤ H)
    (hx : x ∈ Icc H U) (hy : y ∈ Icc H U)
    (hd : ∀ t ∈ Icc H U, HasDerivAt theta (-(t ^ 2 + 1 / 4)⁻¹) t) :
    |x - y| / (5 * U ^ 2) ≤ |theta x - theta y| := by
  let C : ℝ := 1 / (5 * U ^ 2)
  have hH0 : 0 < H := by linarith
  have hHU : H ≤ U := hx.1.trans hx.2
  have hU0 : 0 < U := hH0.trans_le hHU
  have hc : ContinuousOn (fun t => -theta t) (Icc H U) := by
    intro t ht
    exact (hd t ht).neg.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => -theta t) (interior (Icc H U)) := by
    intro t ht
    exact (hd t (interior_subset ht)).neg.differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc H U), C ≤ deriv (fun t => -theta t) t := by
    intro t ht
    have ht' : t ∈ Icc H U := interior_subset ht
    have ht0 : 0 < t := hH0.trans_le ht'.1
    have hsq : t ^ 2 ≤ U ^ 2 :=
      pow_le_pow_left₀ ht0.le ht'.2 2
    have hden : t ^ 2 + 1 / 4 ≤ 5 * U ^ 2 := by nlinarith
    change C ≤ deriv (-theta) t
    rw [(hd t ht').neg.deriv, neg_neg]
    simpa only [C, one_div] using one_div_le_one_div_of_le
      (show 0 < t ^ 2 + 1 / 4 by positivity) hden
  have hgrowth := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc H U) hc hdiff hderiv
  rcases le_total x y with hxy | hyx
  · have h := hgrowth x hx y hy hxy
    have he : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [he]
    have hb := le_abs_self (theta x - theta y)
    dsimp [C] at h
    calc
      _ = (1 / (5 * U ^ 2)) * (y - x) := by ring
      _ ≤ theta x - theta y := by linarith
      _ ≤ _ := hb
  · have h := hgrowth y hy x hx hyx
    have he : |x - y| = x - y := abs_of_nonneg (sub_nonneg.mpr hyx)
    rw [he, abs_sub_comm (theta x) (theta y)]
    have hb := le_abs_self (theta y - theta x)
    dsimp [C] at h
    calc
      _ = (1 / (5 * U ^ 2)) * (x - y) := by ring
      _ ≤ theta y - theta x := by linarith
      _ ≤ _ := hb

lemma norm_sum_of_mem_convexHull_le
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (sets : ι → Set E) (v : ι → E) (B : ℝ)
    (hv : ∀ i, v i ∈ convexHull ℝ (sets i))
    (hb : ∀ u : ι → E, (∀ i, u i ∈ sets i) → ‖∑ i, u i‖ ≤ B) :
    ‖∑ i, v i‖ ≤ B := by
  let L : (ι → E) →ₗ[ℝ] E :=
    { toFun := fun u => ∑ i, u i
      map_add' := by intros; simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply] }
  have hconv : Convex ℝ {u : ι → E | ‖L u‖ ≤ B} := by
    simpa only [Metric.closedBall, dist_zero_right, Set.preimage_ofPred_eq] using!
      (convex_closedBall (0 : E) B).linear_preimage L
  have hprod : v ∈ convexHull ℝ (Set.univ.pi sets) :=
    mem_convexHull_pi (fun i _ => hv i)
  have hsub : Set.univ.pi sets ⊆ {u : ι → E | ‖L u‖ ≤ B} := by
    intro u hu
    exact hb u (fun i => hu i (Set.mem_univ i))
  exact convexHull_min hsub hconv hprod

lemma norm_sum_cluster_averages_le
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ∀ i, κ i → ℝ) (v : ∀ i, κ i → E) (B : ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hselect : ∀ σ : ∀ i, κ i, ‖∑ i, v i (σ i)‖ ≤ B) :
    ‖∑ i, ∑ j, w i j • v i j‖ ≤ B := by
  classical
  apply norm_sum_of_mem_convexHull_le (fun i => Set.range (v i))
    (fun i => ∑ j, w i j • v i j) B
  · intro i
    exact mem_convexHull_of_exists_fintype (w i) (v i) (hw0 i) (hw1 i)
      (fun j => Set.mem_range_self j) rfl
  · intro u hu
    choose σ hσ using hu
    have he : u = fun i => v i (σ i) := by
      funext i
      exact (hσ i).symm
    rw [he]
    exact hselect σ

lemma norm_sq_sum_cluster_averages_le
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ∀ i, κ i → ℝ) (v : ∀ i, κ i → E) (B : ℝ) (hB : 0 ≤ B)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hselect : ∀ σ : ∀ i, κ i, ‖∑ i, v i (σ i)‖ ^ 2 ≤ B) :
    ‖∑ i, ∑ j, w i j • v i j‖ ^ 2 ≤ B := by
  have hs : ‖∑ i, ∑ j, w i j • v i j‖ ≤ Real.sqrt B := by
    apply norm_sum_cluster_averages_le w v (Real.sqrt B) hw0 hw1
    intro σ
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mp
    simpa only [Real.sq_sqrt hB] using hselect σ
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mpr hs
  simpa only [Real.sq_sqrt hB] using hsq

def exponentialPacket {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ j, c j * Complex.exp ((theta j : ℂ) * t * Complex.I)

def exponentialPacketDeriv {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ j, (c j * (theta j : ℂ) * Complex.I) *
    Complex.exp ((theta j : ℂ) * t * Complex.I)

lemma exponentialPacket_hasDerivAt {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    HasDerivAt (exponentialPacket theta c) (exponentialPacketDeriv theta c t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  have hlin : HasDerivAt (fun z : ℂ => (theta j : ℂ) * z * Complex.I)
      ((theta j : ℂ) * Complex.I) (t : ℂ) := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id (t : ℂ)).const_mul (theta j : ℂ)).mul_const Complex.I)
  have h := (hlin.cexp.comp_ofReal).const_mul (c j)
  convert h using 1 <;> ring

lemma exponentialPacket_continuous {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) : Continuous (exponentialPacket theta c) := by
  unfold exponentialPacket
  fun_prop

lemma exponentialPacketDeriv_continuous {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) : Continuous (exponentialPacketDeriv theta c) := by
  unfold exponentialPacketDeriv
  fun_prop

lemma separated_exponential_sample_energy (J : ℕ)
    (theta : Fin J → ℝ) (c : Fin J → ℂ) (delta B : ℝ)
    (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hsep : ∀ i j, i ≠ j → delta ≤ |theta i - theta j|)
    (hbound : ∀ i, |theta i| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖exponentialPacket theta c n‖ ^ 2) ≤
      2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) * ∑ j, ‖c j‖ ^ 2 := by
  let cp : Fin J → ℂ := fun j => c j * (theta j : ℂ) * Complex.I
  let E : ℝ := ∑ j, ‖c j‖ ^ 2
  let Ep : ℝ := ∑ j, ‖cp j‖ ^ 2
  let L : ℝ := 2 * Real.pi / delta
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hfactor : 0 ≤ (N : ℝ) + L := by positivity
  have hEp : Ep ≤ B ^ 2 * E := by
    dsimp [Ep, E]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hsq : (theta j) ^ 2 ≤ B ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg (theta j)) hB).mpr (hbound j)
      simpa only [sq_abs] using h
    calc
      ‖cp j‖ ^ 2 = ‖c j‖ ^ 2 * (theta j) ^ 2 := by
        simp only [cp, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ ‖c j‖ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = B ^ 2 * ‖c j‖ ^ 2 := mul_comm _ _
  have hg := D5.S3.Zeros.Repulsion.SeparatedCauchyGram.exponential_gram_distortion_of_separated
    J theta delta hdelta hsep c 0 N
  have hgp := D5.S3.Zeros.Repulsion.SeparatedCauchyGram.exponential_gram_distortion_of_separated
    J theta delta hdelta hsep cp 0 N
  have hg' : (∫ t in 0..(N : ℝ), ‖exponentialPacket theta c t‖ ^ 2) ≤
      ((N : ℝ) + L) * E := by
    have hb := (le_abs_self _).trans hg
    dsimp [exponentialPacket, L, E] at *
    linarith
  have hgp' : (∫ t in 0..(N : ℝ), ‖exponentialPacketDeriv theta c t‖ ^ 2) ≤
      ((N : ℝ) + L) * (B ^ 2 * E) := by
    have hb := (le_abs_self _).trans hgp
    have hfirst : (∫ t in 0..(N : ℝ), ‖exponentialPacketDeriv theta c t‖ ^ 2) ≤
        ((N : ℝ) + L) * Ep := by
      dsimp [exponentialPacketDeriv, cp, L, Ep] at *
      linarith
    exact hfirst.trans (mul_le_mul_of_nonneg_left hEp hfactor)
  have hsample := D5.S3.Weil.ZeroData.CenteredLi.discrete_sampling
    (exponentialPacket theta c) (exponentialPacketDeriv theta c)
    (exponentialPacket_continuous theta c) (exponentialPacketDeriv_continuous theta c)
    (exponentialPacket_hasDerivAt theta c) N
  have hi : IntervalIntegrable (fun t => ‖exponentialPacket theta c t‖ ^ 2) volume 0 N :=
    ((exponentialPacket_continuous theta c).norm.pow 2).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun t => ‖exponentialPacketDeriv theta c t‖ ^ 2) volume 0 N :=
    ((exponentialPacketDeriv_continuous theta c).norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi hi'] at hsample
  calc
    _ ≤ 2 * ((∫ t in 0..(N : ℝ), ‖exponentialPacket theta c t‖ ^ 2) +
        ∫ t in 0..(N : ℝ), ‖exponentialPacketDeriv theta c t‖ ^ 2) := hsample
    _ ≤ 2 * (((N : ℝ) + L) * E + ((N : ℝ) + L) * (B ^ 2 * E)) :=
      mul_le_mul_of_nonneg_left (add_le_add hg' hgp') (by norm_num)
    _ = 2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) *
        ∑ j, ‖c j‖ ^ 2 := by dsimp [L, E]; ring

lemma separated_exponential_sample_energy_fintype
    {ι : Type*} [Fintype ι]
    (theta : ι → ℝ) (c : ι → ℂ) (delta B : ℝ)
    (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hsep : ∀ i j, i ≠ j → delta ≤ |theta i - theta j|)
    (hbound : ∀ i, |theta i| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖exponentialPacket theta c n‖ ^ 2) ≤
      2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) * ∑ j, ‖c j‖ ^ 2 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsep' : ∀ i j : Fin (Fintype.card ι), i ≠ j →
      delta ≤ |theta (e i) - theta (e j)| := by
    intro i j hij
    exact hsep (e i) (e j) (fun h => hij (e.injective h))
  have h := separated_exponential_sample_energy (Fintype.card ι)
    (fun i => theta (e i)) (fun i => c (e i)) delta B hdelta hB
    hsep' (fun i => hbound (e i)) N
  have hpacket (t : ℝ) : exponentialPacket (fun i => theta (e i))
      (fun i => c (e i)) t = exponentialPacket theta c t := by
    exact e.sum_comp (fun i => c i * Complex.exp ((theta i : ℂ) * t * Complex.I))
  have hcoeff : (∑ i : Fin (Fintype.card ι), ‖c (e i)‖ ^ 2) =
      ∑ i : ι, ‖c i‖ ^ 2 := e.sum_comp (fun i => ‖c i‖ ^ 2)
  simpa only [hpacket, hcoeff] using h

def complexSample (f : ℕ → ℂ) (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => f n)

lemma complexSample_norm_sq (f : ℕ → ℂ) (N : ℕ) :
    ‖complexSample f N‖ ^ 2 = ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fin.sum_univ_eq_sum_range (fun n => ‖f n‖ ^ 2) N

lemma complexSample_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℂ) (N : ℕ) :
    complexSample (fun n => ∑ i, f i n) N = ∑ i, complexSample (f i) N := by
  apply PiLp.ext
  intro n
  simp only [WithLp.ofLp_sum, Finset.sum_apply, complexSample, WithLp.ofLp_toLp]

lemma complexSample_smul (r : ℝ) (f : ℕ → ℂ) (N : ℕ) :
    complexSample (fun n => r • f n) N = r • complexSample f N := by
  ext n
  rfl

lemma averaged_separated_exponential_sample_energy
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (theta : ∀ i, κ i → ℝ) (u : ∀ i, κ i → ℂ)
    (A : ι → ℝ) (w : ∀ i, κ i → ℝ) (delta B : ℝ)
    (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hu : ∀ i j, ‖u i j‖ = 1)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hsep : ∀ (sigma : ∀ i, κ i) i j, i ≠ j →
      delta ≤ |theta i (sigma i) - theta j (sigma j)|)
    (hbound : ∀ i j, |theta i j| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖∑ i, ∑ j, w i j • ((A i : ℂ) * u i j *
        Complex.exp ((theta i j : ℂ) * n * Complex.I))‖ ^ 2) ≤
      2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) * ∑ i, (A i) ^ 2 := by
  classical
  let v : ∀ i, κ i → EuclideanSpace ℂ (Fin N) := fun i j =>
    complexSample (fun n => (A i : ℂ) * u i j *
      Complex.exp ((theta i j : ℂ) * n * Complex.I)) N
  let K : ℝ := 2 * ((N : ℝ) + 2 * Real.pi / delta) *
    (1 + B ^ 2) * ∑ i, (A i) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hselect (sigma : ∀ i, κ i) : ‖∑ i, v i (sigma i)‖ ^ 2 ≤ K := by
    have hb := separated_exponential_sample_energy_fintype
      (fun i => theta i (sigma i)) (fun i => (A i : ℂ) * u i (sigma i))
      delta B hdelta hB (hsep sigma) (fun i => hbound i (sigma i)) N
    have hcoeff : (∑ i, ‖(A i : ℂ) * u i (sigma i)‖ ^ 2) = ∑ i, (A i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hv : (∑ i, v i (sigma i)) = complexSample
        (fun n => exponentialPacket (fun i => theta i (sigma i))
          (fun i => (A i : ℂ) * u i (sigma i)) n) N := by
      simpa only [v, exponentialPacket, Complex.ofReal_natCast] using
        (complexSample_sum (fun i n => (A i : ℂ) * u i (sigma i) *
          Complex.exp ((theta i (sigma i) : ℂ) * n * Complex.I)) N).symm
    rw [hv, complexSample_norm_sq]
    simpa only [K, hcoeff] using hb
  have havg := norm_sq_sum_cluster_averages_le w v K hK hw0 hw1 hselect
  have hphysical : (∑ i, ∑ j, w i j • v i j) = complexSample
      (fun n => ∑ i, ∑ j, w i j • ((A i : ℂ) * u i j *
        Complex.exp ((theta i j : ℂ) * n * Complex.I))) N := by
    simp only [v, complexSample_sum, complexSample_smul]
  rw [hphysical, complexSample_norm_sq] at havg
  exact havg

lemma clustered_exponential_sample_energy
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (theta : ∀ i, κ i → ℝ) (c : ∀ i, κ i → ℂ)
    (delta B : ℝ) (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hc : ∀ i j, c i j ≠ 0)
    (hmass : ∀ i, 0 < ∑ j, ‖c i j‖)
    (hsep : ∀ (sigma : ∀ i, κ i) i j, i ≠ j →
      delta ≤ |theta i (sigma i) - theta j (sigma j)|)
    (hbound : ∀ i j, |theta i j| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖∑ i, ∑ j, c i j * Complex.exp ((theta i j : ℂ) * n * Complex.I)‖ ^ 2) ≤
      2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) *
        ∑ i, (∑ j, ‖c i j‖) ^ 2 := by
  classical
  let A : ι → ℝ := fun i => ∑ j, ‖c i j‖
  let w : ∀ i, κ i → ℝ := fun i j => ‖c i j‖ / A i
  let u : ∀ i, κ i → ℂ := fun i j => c i j / (‖c i j‖ : ℂ)
  have hA (i : ι) : 0 < A i := hmass i
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => div_nonneg (norm_nonneg _) (hA i).le
  have hw1 : ∀ i, ∑ j, w i j = 1 := by
    intro i
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self (hA i).ne'
  have hu : ∀ i j, ‖u i j‖ = 1 := by
    intro i j
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hc i j))]
  have hid (i : ι) (j : κ i) (n : ℕ) :
      w i j • ((A i : ℂ) * u i j * Complex.exp ((theta i j : ℂ) * n * Complex.I)) =
        c i j * Complex.exp ((theta i j : ℂ) * n * Complex.I) := by
    dsimp [w, u]
    change ((‖c i j‖ / A i : ℝ) : ℂ) *
      ((A i : ℂ) * (c i j / (‖c i j‖ : ℂ)) *
        Complex.exp ((theta i j : ℂ) * n * Complex.I)) = _
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hA i).ne',
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i j))]
    <;> ring
  have hb := averaged_separated_exponential_sample_energy theta u A w delta B
    hdelta hB hu hw0 hw1 hsep hbound N
  simpa only [hid, A] using hb

lemma finset_clustered_sample_energy
    {α : Type*} (s : Finset α) (bin : α → ℕ)
    (theta : α → ℝ) (c : α → ℂ) (delta B : ℝ)
    (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hc : ∀ j ∈ s, c j ≠ 0)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, bin j ≠ bin k → delta ≤ |theta j - theta k|)
    (hbound : ∀ j ∈ s, |theta j| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)‖ ^ 2) ≤
      2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) *
        ∑ k ∈ s.image bin, (∑ j ∈ s.filter (fun j => bin j = k), ‖c j‖) ^ 2 := by
  classical
  let I : Type := s.image bin
  let fiber : I → Finset α := fun i => s.filter (fun j => bin j = i.val)
  let κ : I → Type _ := fun i => fiber i
  let theta' : ∀ i, κ i → ℝ := fun _ j => theta j.val
  let c' : ∀ i, κ i → ℂ := fun _ j => c j.val
  have hmem (i : I) (j : κ i) : j.val ∈ s := (Finset.mem_filter.mp j.property).1
  have hbin (i : I) (j : κ i) : bin j.val = i.val := (Finset.mem_filter.mp j.property).2
  have hmass (i : I) : 0 < ∑ j : κ i, ‖c' i j‖ := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp i.property
    have hjfiber : j ∈ fiber i := Finset.mem_filter.mpr ⟨hj, he⟩
    let j' : κ i := ⟨j, hjfiber⟩
    apply Finset.sum_pos' (fun j _ => norm_nonneg _)
    exact ⟨j', Finset.mem_univ _, norm_pos_iff.mpr (hc j hj)⟩
  have hselections : ∀ (sigma : ∀ i, κ i) i j, i ≠ j →
      delta ≤ |theta' i (sigma i) - theta' j (sigma j)| := by
    intro sigma i j hij
    apply hsep _ (hmem i (sigma i)) _ (hmem j (sigma j))
    intro he
    apply hij
    apply Subtype.ext
    simpa only [hbin] using he
  have hb := clustered_exponential_sample_energy theta' c' delta B hdelta hB
    (fun i j => hc j.val (hmem i j)) hmass hselections
    (fun i j => hbound j.val (hmem i j)) N
  have hsum (n : ℕ) : (∑ i : I, ∑ j : κ i,
      c' i j * Complex.exp ((theta' i j : ℂ) * n * Complex.I)) =
      ∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I) := by
    let f : α → ℂ := fun j => c j * Complex.exp ((theta j : ℂ) * n * Complex.I)
    have hi (i : I) : (∑ j : κ i, f j.val) = ∑ j ∈ fiber i, f j :=
      Finset.sum_coe_sort (fiber i) f
    change (∑ i : I, ∑ j : κ i, f j.val) = ∑ j ∈ s, f j
    simp_rw [hi]
    exact (Finset.sum_coe_sort (s.image bin)
      (fun k => ∑ j ∈ s.filter (fun j => bin j = k), f j)).trans
      (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩) f)
  have henergy : (∑ i : I, (∑ j : κ i, ‖c' i j‖) ^ 2) =
      ∑ k ∈ s.image bin, (∑ j ∈ s.filter (fun j => bin j = k), ‖c j‖) ^ 2 := by
    have hi (i : I) : (∑ j : κ i, ‖c' i j‖) = ∑ j ∈ fiber i, ‖c j‖ :=
      Finset.sum_coe_sort (fiber i) (fun j => ‖c j‖)
    simp_rw [hi]
    exact Finset.sum_coe_sort (s.image bin)
      (fun k => (∑ j ∈ s.filter (fun j => bin j = k), ‖c j‖) ^ 2)
  simpa only [hsum, henergy] using hb

def clusterMassEnergy {α : Type*} (s : Finset α) (bin : α → ℕ) (c : α → ℂ) : ℝ :=
  ∑ k ∈ s.image bin, (∑ j ∈ s.filter (fun j => bin j = k), ‖c j‖) ^ 2

lemma clusterMassEnergy_mono {α : Type*} (s t : Finset α) (bin : α → ℕ) (c : α → ℂ)
    (hst : s ⊆ t) : clusterMassEnergy s bin c ≤ clusterMassEnergy t bin c := by
  classical
  unfold clusterMassEnergy
  calc
    _ ≤ ∑ k ∈ s.image bin, (∑ j ∈ t.filter (fun j => bin j = k), ‖c j‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply (sq_le_sq₀ (Finset.sum_nonneg (by intros; positivity))
        (Finset.sum_nonneg (by intros; positivity))).mpr
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter (fun j => bin j = k) hst)
        (by intros; positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hst)
      (by intros; positivity)

lemma two_parity_clustered_sample_energy
    {α : Type*} (s : Finset α) (bin : α → ℕ)
    (theta : α → ℝ) (c : α → ℂ) (delta B : ℝ)
    (hdelta : 0 < delta) (hB : 0 ≤ B)
    (hc : ∀ j ∈ s, c j ≠ 0)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, bin j ≠ bin k →
      bin j % 2 = bin k % 2 → delta ≤ |theta j - theta k|)
    (hbound : ∀ j ∈ s, |theta j| ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)‖ ^ 2) ≤
      8 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2) *
        clusterMassEnergy s bin c := by
  classical
  let s₀ := s.filter (fun j => bin j % 2 = 0)
  let s₁ := s.filter (fun j => ¬ bin j % 2 = 0)
  let F (t : Finset α) (n : ℕ) : ℂ :=
    ∑ j ∈ t, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)
  let C : ℝ := 2 * ((N : ℝ) + 2 * Real.pi / delta) * (1 + B ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsub₀ : s₀ ⊆ s := Finset.filter_subset _ _
  have hsub₁ : s₁ ⊆ s := Finset.filter_subset _ _
  have hp₀ : ∑ n ∈ Finset.range N, ‖F s₀ n‖ ^ 2 ≤
      C * clusterMassEnergy s bin c := by
    have h := finset_clustered_sample_energy s₀ bin theta c delta B hdelta hB
      (fun j hj => hc j (hsub₀ hj)) (by
        intro j hj k hk hne
        apply hsep j (hsub₀ hj) k (hsub₀ hk) hne
        exact (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
      (fun j hj => hbound j (hsub₀ hj)) N
    exact h.trans (mul_le_mul_of_nonneg_left
      (clusterMassEnergy_mono s₀ s bin c hsub₀) hC)
  have hp₁ : ∑ n ∈ Finset.range N, ‖F s₁ n‖ ^ 2 ≤
      C * clusterMassEnergy s bin c := by
    have h := finset_clustered_sample_energy s₁ bin theta c delta B hdelta hB
      (fun j hj => hc j (hsub₁ hj)) (by
        intro j hj k hk hne
        apply hsep j (hsub₁ hj) k (hsub₁ hk) hne
        have hj' := (Finset.mem_filter.mp hj).2
        have hk' := (Finset.mem_filter.mp hk).2
        have hjlt := Nat.mod_lt (bin j) (by norm_num : 0 < 2)
        have hklt := Nat.mod_lt (bin k) (by norm_num : 0 < 2)
        omega)
      (fun j hj => hbound j (hsub₁ hj)) N
    exact h.trans (mul_le_mul_of_nonneg_left
      (clusterMassEnergy_mono s₁ s bin c hsub₁) hC)
  have hsplit (n : ℕ) : F s n = F s₀ n + F s₁ n := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun j => bin j % 2 = 0)
      (fun j => c j * Complex.exp ((theta j : ℂ) * n * Complex.I))).symm
  have hpoint (n : ℕ) : ‖F s n‖ ^ 2 ≤ 2 * (‖F s₀ n‖ ^ 2 + ‖F s₁ n‖ ^ 2) := by
    rw [hsplit]
    have h := (sq_le_sq₀ (norm_nonneg (F s₀ n + F s₁ n))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (F s₀ n) (F s₁ n))
    nlinarith [sq_nonneg (‖F s₀ n‖ - ‖F s₁ n‖)]
  have hs := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => hpoint n)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  calc
    _ ≤ 2 * ((∑ n ∈ Finset.range N, ‖F s₀ n‖ ^ 2) +
        ∑ n ∈ Finset.range N, ‖F s₁ n‖ ^ 2) := hs
    _ ≤ 2 * (C * clusterMassEnergy s bin c + C * clusterMassEnergy s bin c) :=
      mul_le_mul_of_nonneg_left (add_le_add hp₀ hp₁) (by norm_num)
    _ = _ := by dsimp [C]; ring

def binEnergyMajorant (k : ℕ) : ℝ :=
  if 16 ≤ k then (Real.log ((k : ℝ) + 3)) ^ 2 / (k : ℝ) ^ 2 else 0

lemma binEnergyMajorant_nonneg (k : ℕ) : 0 ≤ binEnergyMajorant k := by
  unfold binEnergyMajorant
  split_ifs <;> positivity

lemma summable_binEnergyMajorant : Summable binEnergyMajorant := by
  have hlog : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 2
      (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1)
    have hn := (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually h
    filter_upwards [hn] with n hn
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul] using hn
  have hf : Summable (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    apply Summable.of_norm_bounded_eventually_nat hp
    filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤
          (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) = 1 / 2 - 2 by norm_num,
          Real.rpow_sub hnR, Real.rpow_two]
  apply Summable.of_nonneg_of_le binEnergyMajorant_nonneg _ (hf.mul_left 4)
  intro k
  unfold binEnergyMajorant
  split_ifs with hk
  · have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : 0 < (k : ℝ) := by linarith
    have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hlog1 : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
    have hlog : Real.log ((k : ℝ) + 3) ≤ 2 * Real.log (k : ℝ) := by
      calc
        _ ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    have hs := (sq_le_sq₀ hlog1 (mul_nonneg (by norm_num) hlog0)).mpr hlog
    have hb := div_le_div_of_nonneg_right hs (sq_nonneg (k : ℝ))
    convert hb using 1 <;> ring
  · positivity

lemma local_count_absolute_bin_weight (S : Spectrum) (hlocal : LocalCount S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : Finset S.index) (w : S.index → ℝ) (k : ℕ),
      16 ≤ k → (∀ j ∈ s, w j ≤ (S.mult j : ℝ) / S.gamma j) →
      binWeight S s 0 w k ≤ 2 * A * Real.log ((k : ℝ) + 3) / k := by
  classical
  obtain ⟨A, hA, hcount⟩ := hlocal
  refine ⟨A, hA, ?_⟩
  intro s w k hk hw
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hslice : ∀ j ∈ binSlice S s 0 k,
      (k : ℝ) ≤ S.gamma j ∧ S.gamma j < (k : ℝ) + 1 := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    simpa only [zero_add, he] using unitBin_bounds (S.gamma_pos j).le
  have hmass := finite_interval_mass_le S (binSlice S s 0 k)
    (a := (k : ℝ) - 1) (b := (k : ℝ) + 1) (by linarith)
    (fun j hj => ⟨by linarith [(hslice j hj).1], (hslice j hj).2.le⟩)
  have hc₀ := hcount ((k : ℝ) - 1) (by linarith)
  have hc₁ := hcount (k : ℝ) hk0.le
  have hlog : Real.log ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmass' : binMass S s 0 k ≤ 2 * A * Real.log ((k : ℝ) + 3) := by
    have he : (k : ℝ) - 1 + 1 = k := by ring
    have he' : (k : ℝ) - 1 + 3 = (k : ℝ) + 2 := by ring
    rw [he, he'] at hc₀
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A by linarith)
    dsimp [binMass]
    linarith
  calc
    _ ≤ ∑ j ∈ binSlice S s 0 k, (S.mult j : ℝ) / k := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hw j (Finset.mem_filter.mp hj).1).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk0 (hslice j hj).1)
    _ = binMass S s 0 k / k := by
      simpa only [binMass] using
        (Finset.sum_div (binSlice S s 0 k) (fun j => (S.mult j : ℝ)) (k : ℝ)).symm
    _ ≤ 2 * A * Real.log ((k : ℝ) + 3) / k :=
      div_le_div_of_nonneg_right hmass' hk0.le

lemma local_count_absolute_bin_energy (S : Spectrum) (hlocal : LocalCount S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : Finset S.index) (w : S.index → ℝ),
      (∀ j ∈ s, (16 : ℝ) ≤ S.gamma j) →
      (∀ j ∈ s, 0 ≤ w j) →
      (∀ j ∈ s, w j ≤ (S.mult j : ℝ) / S.gamma j) →
      (∑ k ∈ occupiedBins S s 0, (binWeight S s 0 w k) ^ 2) ≤
        4 * A ^ 2 * ∑ k ∈ occupiedBins S s 0, binEnergyMajorant k := by
  classical
  obtain ⟨A, hA, hbound⟩ := local_count_absolute_bin_weight S hlocal
  refine ⟨A, hA, ?_⟩
  intro s w hs hw0 hw
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hk
  have hk16 : 16 ≤ k := by
    rw [← he]
    exact Nat.le_floor (by simpa [unitBin] using hs j hj)
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hb := hbound s w k hk16 hw
  have hb0 := binWeight_nonneg S s 0 w hw0 k
  have hmajor0 : 0 ≤ 2 * A * Real.log ((k : ℝ) + 3) / k := by
    have hlog : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
    have hA0 : 0 ≤ A := by linarith
    positivity
  have hsq := (sq_le_sq₀ hb0 hmajor0).mpr hb
  unfold binEnergyMajorant
  rw [if_pos hk16]
  calc
    _ ≤ (2 * A * Real.log ((k : ℝ) + 3) / k) ^ 2 := hsq
    _ = 4 * A ^ 2 * ((Real.log ((k : ℝ) + 3)) ^ 2 / (k : ℝ) ^ 2) := by ring

def binEnergyTail (K : ℕ) : ℝ := ∑' k : ℕ, binEnergyMajorant (k + K)

lemma binEnergyTail_nonneg (K : ℕ) : 0 ≤ binEnergyTail K :=
  tsum_nonneg (fun _ => binEnergyMajorant_nonneg _)

lemma binEnergyTail_tendsto_zero :
    Tendsto binEnergyTail atTop (nhds 0) := by
  have hs := summable_binEnergyMajorant.hasSum.tendsto_sum_nat
  have he (K : ℕ) : binEnergyTail K =
      (∑' k : ℕ, binEnergyMajorant k) - ∑ k ∈ Finset.range K, binEnergyMajorant k := by
    have h := summable_binEnergyMajorant.sum_add_tsum_nat_add K
    dsimp [binEnergyTail]
    linarith
  have ht := hs.const_sub (∑' k : ℕ, binEnergyMajorant k)
  simpa only [← he, sub_self] using ht

lemma finite_binEnergyMajorant_le_tail (b : Finset ℕ) (K : ℕ)
    (hb : ∀ k ∈ b, K ≤ k) :
    (∑ k ∈ b, binEnergyMajorant k) ≤ binEnergyTail K := by
  classical
  have hsum : (∑ n ∈ b.image (fun k => k - K), binEnergyMajorant (n + K)) =
      ∑ k ∈ b, binEnergyMajorant k := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.sub_add_cancel (hb k hk)]
    · intro j hj k hk he
      change j - K = k - K at he
      have hj' := hb j hj
      have hk' := hb k hk
      omega
  rw [← hsum]
  exact sum_le_hasSum (b.image (fun k => k - K))
    (fun k _ => binEnergyMajorant_nonneg (k + K))
    ((summable_nat_add_iff K).mpr summable_binEnergyMajorant).hasSum

lemma occupied_absolute_bin_ge (S : Spectrum) (s : Finset S.index) (K : ℕ)
    (hs : ∀ j ∈ s, (K : ℝ) ≤ S.gamma j) :
    ∀ k ∈ occupiedBins S s 0, K ≤ k := by
  classical
  intro k hk
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hk
  rw [← he]
  apply Nat.le_floor
  simpa only [unitBin, sub_zero] using hs j hj

lemma local_count_absolute_bin_energy_tail (S : Spectrum) (hlocal : LocalCount S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : Finset S.index) (w : S.index → ℝ) (K : ℕ),
      16 ≤ K → (∀ j ∈ s, (K : ℝ) ≤ S.gamma j) →
      (∀ j ∈ s, 0 ≤ w j) →
      (∀ j ∈ s, w j ≤ (S.mult j : ℝ) / S.gamma j) →
      (∑ k ∈ occupiedBins S s 0, (binWeight S s 0 w k) ^ 2) ≤
        4 * A ^ 2 * binEnergyTail K := by
  obtain ⟨A, hA, hbound⟩ := local_count_absolute_bin_energy S hlocal
  refine ⟨A, hA, ?_⟩
  intro s w K hK hs hw0 hw
  have hs16 : ∀ j ∈ s, (16 : ℝ) ≤ S.gamma j := by
    intro j hj
    exact (show (16 : ℝ) ≤ K by exact_mod_cast hK).trans (hs j hj)
  exact (hbound s w hs16 hw0 hw).trans
    (mul_le_mul_of_nonneg_left
      (finite_binEnergyMajorant_le_tail (occupiedBins S s 0) K
        (occupied_absolute_bin_ge S s K hs)) (by positivity))

lemma paired_real_sum_sample_energy {α : Type*} (s : Finset α)
    (theta : α → ℝ) (c : α → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (2 * (∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)).re) ^ 2) ≤
      4 * ∑ n ∈ Finset.range N,
        ‖∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let z : ℂ := ∑ j ∈ s, c j * Complex.exp ((theta j : ℂ) * n * Complex.I)
  have h := (sq_le_sq₀ (abs_nonneg z.re) (norm_nonneg z)).mpr
    (Complex.abs_re_le_norm z)
  rw [sq_abs] at h
  change (2 * z.re) ^ 2 ≤ 4 * ‖z‖ ^ 2
  nlinarith

lemma local_count_paired_finite_tail (S : Spectrum) (hlocal : LocalCount S)
    (theta : ℝ → ℝ)
    (htheta : ∀ t, 0 < t → |theta t| ≤ 1 / t)
    (hdtheta : ∀ t, 0 < t → HasDerivAt theta (-(t ^ 2 + 1 / 4)⁻¹) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset S.index) (c : S.index → ℂ)
      (K N : ℕ) (U : ℝ),
      16 ≤ K → (K : ℝ) ≤ U → U ^ 2 ≤ (N : ℝ) →
      (∀ j ∈ s, (K : ℝ) ≤ S.gamma j ∧ S.gamma j ≤ U) →
      (∀ j ∈ s, c j ≠ 0) →
      (∀ j ∈ s, ‖c j‖ ≤ (S.mult j : ℝ) / S.gamma j) →
      meanSquare (fun n => 2 * (∑ j ∈ s,
        c j * Complex.exp ((theta (S.gamma j) : ℂ) * n * Complex.I)).re) N ≤
        C * binEnergyTail K := by
  obtain ⟨A, hA, henergy⟩ := local_count_absolute_bin_energy_tail S hlocal
  let C : ℝ := 256 * A ^ 2 * (1 + 10 * Real.pi)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s c K N U hK hKU hUN hs hc hnorm
  have hKR : (16 : ℝ) ≤ K := by exact_mod_cast hK
  have hU0 : 0 < U := by linarith
  have hN0 : 0 < (N : ℝ) := (sq_pos_of_pos hU0).trans_le hUN
  let delta : ℝ := 1 / (5 * U ^ 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hbound : ∀ j ∈ s, |theta (S.gamma j)| ≤ (1 : ℝ) := by
    intro j hj
    exact (htheta _ (S.gamma_pos j)).trans
      ((div_le_one (S.gamma_pos j)).mpr (by linarith [(hs j hj).1]))
  have hsep : ∀ j ∈ s, ∀ k ∈ s,
      unitBin 0 (S.gamma j) ≠ unitBin 0 (S.gamma k) →
      unitBin 0 (S.gamma j) % 2 = unitBin 0 (S.gamma k) % 2 →
      delta ≤ |theta (S.gamma j) - theta (S.gamma k)| := by
    intro j hj k hk hne hpar
    have hg := unitBin_same_parity_separated (S.gamma_pos j).le
      (S.gamma_pos k).le hne hpar
    have ht := angle_separation_from_derivative theta hKR (hs j hj) (hs k hk)
      (fun t ht => hdtheta t (by linarith [ht.1]))
    exact (div_le_div_of_nonneg_right hg (show 0 ≤ 5 * U ^ 2 by positivity)).trans ht
  have hp := two_parity_clustered_sample_energy s
    (fun j => unitBin 0 (S.gamma j)) (fun j => theta (S.gamma j)) c
    delta 1 hdelta (by norm_num) hc hsep hbound N
  have he := henergy s (fun j => ‖c j‖) K hK (fun j hj => (hs j hj).1)
    (fun j _ => norm_nonneg (c j)) hnorm
  have he' : clusterMassEnergy s (fun j => unitBin 0 (S.gamma j)) c ≤
      4 * A ^ 2 * binEnergyTail K := he
  have hformula : 2 * Real.pi / delta = 10 * Real.pi * U ^ 2 := by
    dsimp [delta]
    field_simp [hU0.ne']
    <;> ring
  rw [hformula] at hp
  have hfac : 0 ≤ 8 * ((N : ℝ) + 10 * Real.pi * U ^ 2) * (1 + (1 : ℝ) ^ 2) := by
    positivity
  have hp' := hp.trans (mul_le_mul_of_nonneg_left he' hfac)
  have hreal := paired_real_sum_sample_energy s (fun j => theta (S.gamma j)) c N
  have htotal := hreal.trans (mul_le_mul_of_nonneg_left hp' (by norm_num : (0 : ℝ) ≤ 4))
  have hsize : (N : ℝ) + 10 * Real.pi * U ^ 2 ≤ (1 + 10 * Real.pi) * N := by
    have h := mul_le_mul_of_nonneg_left hUN (show 0 ≤ 10 * Real.pi by positivity)
    nlinarith
  unfold meanSquare
  apply (div_le_iff₀ hN0).mpr
  have ht : 0 ≤ binEnergyTail K := binEnergyTail_nonneg K
  have hh := mul_le_mul_of_nonneg_right hsize
    (show 0 ≤ 256 * A ^ 2 * binEnergyTail K by positivity)
  dsimp [C]
  nlinarith only [htotal, hh]

lemma norm_a_le_inv {t : ℝ} (ht : 0 < t) : ‖a t‖ ≤ 1 / t := by
  have hsq : t ^ 2 ≤ cayleyDenom t := by dsimp [cayleyDenom]; nlinarith
  have hsqrt : t ≤ Real.sqrt (cayleyDenom t) := by
    apply (sq_le_sq₀ ht.le (Real.sqrt_nonneg _)).mp
    simpa only [Real.sq_sqrt (cayleyDenom_pos t).le] using hsq
  rw [norm_a]
  simpa only [one_div] using one_div_le_one_div_of_le ht hsqrt

def spectrumCoefficient (S : Spectrum) (j : S.index) : ℂ :=
  (S.mult j : ℂ) * a (S.gamma j)

lemma spectrumCoefficient_ne_zero (S : Spectrum) (j : S.index) :
    spectrumCoefficient S j ≠ 0 := by
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (S.mult_pos j).ne')
    (inv_ne_zero (a_denominator_ne_zero (S.gamma j)))

lemma spectrumCoefficient_norm_le (S : Spectrum) (j : S.index) :
    ‖spectrumCoefficient S j‖ ≤ (S.mult j : ℝ) / S.gamma j := by
  rw [spectrumCoefficient, norm_mul, Complex.norm_natCast]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left (norm_a_le_inv (S.gamma_pos j)) (Nat.cast_nonneg (S.mult j))

lemma spectrumCoefficient_norm_sq (S : Spectrum) (j : S.index) :
    ‖spectrumCoefficient S j‖ ^ 2 =
      (S.mult j : ℝ) ^ 2 / cayleyDenom (S.gamma j) := by
  rw [spectrumCoefficient, norm_mul, Complex.norm_natCast, mul_pow, norm_a_sq]
  rfl

lemma packet_difference_eq_sum (S : Spectrum) {T U : ℝ} (hTU : T ≤ U) (n : ℕ) :
    packet S U n - packet S T n =
      ∑ j ∈ S.cut U \ S.cut T, (S.mult j : ℝ) * kernel n (S.gamma j) := by
  classical
  have h := Finset.sum_sdiff
    (f := fun j => (S.mult j : ℝ) * kernel n (S.gamma j)) (cut_mono S hTU)
  change (∑ j ∈ S.cut U \ S.cut T, (S.mult j : ℝ) * kernel n (S.gamma j)) +
    packet S T n = packet S U n at h
  linarith

lemma finite_kernel_sum_eq_paired_exponential (S : Spectrum) (s : Finset S.index) (n : ℕ) :
    (∑ j ∈ s, (S.mult j : ℝ) * kernel n (S.gamma j)) =
      2 * (∑ j ∈ s, spectrumCoefficient S j *
        Complex.exp ((theta (S.gamma j) : ℂ) * n * Complex.I)).re := by
  classical
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : q (S.gamma j) ^ n =
      Complex.exp ((theta (S.gamma j) : ℂ) * n * Complex.I) := by
    rw [q_pow_eq_exp_theta]
    congr 1
    ring
  simp only [kernel, spectrumCoefficient, hexp]
  rw [mul_assoc ((S.mult j : ℂ))]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  ring

lemma packet_difference_meanSquare_le_tail (S : Spectrum) (hlocal : LocalCount S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K N : ℕ) (T U : ℝ),
      16 ≤ K → (K : ℝ) ≤ T → T ≤ U → U ^ 2 ≤ (N : ℝ) →
      meanSquare (fun n => packet S U n - packet S T n) N ≤ C * binEnergyTail K := by
  classical
  obtain ⟨C, hC, hp⟩ := local_count_paired_finite_tail S hlocal theta
    (fun t ht => by rw [abs_of_pos (theta_pos t)]; exact theta_le_inv ht)
    (fun t _ => by simpa only [cayleyDenom, neg_div, one_div] using hasDerivAt_theta t)
  refine ⟨C, hC, ?_⟩
  intro K N T U hK hKT hTU hUN
  let s := S.cut U \ S.cut T
  have hs : ∀ j ∈ s, (K : ℝ) ≤ S.gamma j ∧ S.gamma j ≤ U := by
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    have hjU := (mem_cut S U j).mp hj'.1
    have hjT : T < S.gamma j := lt_of_not_ge (fun h => hj'.2 ((mem_cut S T j).mpr h))
    exact ⟨hKT.trans hjT.le, hjU⟩
  have h := hp s (spectrumCoefficient S) K N U hK (hKT.trans hTU) hUN hs
    (fun j _ => spectrumCoefficient_ne_zero S j) (fun j _ => spectrumCoefficient_norm_le S j)
  have he (n : ℕ) : packet S U n - packet S T n =
      2 * (∑ j ∈ s, spectrumCoefficient S j *
        Complex.exp ((theta (S.gamma j) : ℂ) * n * Complex.I)).re := by
    rw [packet_difference_eq_sum S hTU]
    exact finite_kernel_sum_eq_paired_exponential S s n
  simpa only [← he] using h

def spectrumDiagonal (S : Spectrum) (j : S.index) : ℝ :=
  2 * (S.mult j : ℝ) ^ 2 / cayleyDenom (S.gamma j)

lemma spectrumDiagonal_nonneg (S : Spectrum) (j : S.index) :
    0 ≤ spectrumDiagonal S j := by
  unfold spectrumDiagonal
  exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (cayleyDenom_pos _).le

lemma spectrumDiagonal_eq_norm_sq (S : Spectrum) (j : S.index) :
    spectrumDiagonal S j = 2 * ‖spectrumCoefficient S j‖ ^ 2 := by
  rw [spectrumCoefficient_norm_sq]
  unfold spectrumDiagonal
  ring

lemma finite_spectrumDiagonal_le_cluster_energy (S : Spectrum) (s : Finset S.index) :
    (∑ j ∈ s, spectrumDiagonal S j) ≤
      2 * clusterMassEnergy s (fun j => unitBin 0 (S.gamma j)) (spectrumCoefficient S) := by
  classical
  simp only [spectrumDiagonal_eq_norm_sq]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hsplit := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := occupiedBins S s 0)
    (g := fun j => unitBin 0 (S.gamma j))
    (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    (fun j => ‖spectrumCoefficient S j‖ ^ 2)
  rw [← hsplit]
  apply Finset.sum_le_sum
  intro k _
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg (spectrumCoefficient S j))

lemma finite_spectrumDiagonal_tail_le (S : Spectrum) (hlocal : LocalCount S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : Finset S.index) (K : ℕ),
      16 ≤ K → (∀ j ∈ s, (K : ℝ) ≤ S.gamma j) →
      (∑ j ∈ s, spectrumDiagonal S j) ≤ 8 * A ^ 2 * binEnergyTail K := by
  obtain ⟨A, hA, henergy⟩ := local_count_absolute_bin_energy_tail S hlocal
  refine ⟨A, hA, ?_⟩
  intro s K hK hs
  have h := henergy s (fun j => ‖spectrumCoefficient S j‖) K hK hs
    (fun j _ => norm_nonneg _) (fun j _ => spectrumCoefficient_norm_le S j)
  have hc : clusterMassEnergy s (fun j => unitBin 0 (S.gamma j))
      (spectrumCoefficient S) ≤ 4 * A ^ 2 * binEnergyTail K := h
  have hh := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)
  exact (finite_spectrumDiagonal_le_cluster_energy S s).trans (by nlinarith only [hh])

lemma spectrumDiagonal_summable (S : Spectrum) (hlocal : LocalCount S) :
    Summable (spectrumDiagonal S) := by
  classical
  obtain ⟨A, hA, htail⟩ := finite_spectrumDiagonal_tail_le S hlocal
  let bound : ℝ := (∑ j ∈ S.cut 16, spectrumDiagonal S j) +
    8 * A ^ 2 * binEnergyTail 16
  apply summable_of_sum_le (c := bound) (spectrumDiagonal_nonneg S)
  intro s
  let low := s.filter (fun j => S.gamma j ≤ 16)
  let high := s.filter (fun j => ¬ S.gamma j ≤ 16)
  have hlo : (∑ j ∈ low, spectrumDiagonal S j) ≤
      ∑ j ∈ S.cut 16, spectrumDiagonal S j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact (mem_cut S 16 j).mpr (Finset.mem_filter.mp hj).2
    · intro j _ _
      exact spectrumDiagonal_nonneg S j
  have hhi := htail high 16 (by norm_num) (by
    intro j hj
    exact (lt_of_not_ge (Finset.mem_filter.mp hj).2).le)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun j => S.gamma j ≤ 16) (spectrumDiagonal S)
  dsimp [low, high] at hlo hhi
  dsimp [bound]
  linarith

end D5.S3.Weil.ZeroData.CenteredLi.PacketBounds
