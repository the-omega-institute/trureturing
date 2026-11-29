/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Trace
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted chordal dual pairings reduce to spherical moment bounds via orthogonal projection. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.GainPotential
import D5.S3.Combinatorics.Graph.Chordal.ChordalScalarFit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open scoped BigOperators InnerProductSpace
open SimpleGraph

variable {I V X : Type*} [Fintype I] [Finite V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem padded_inner {n d : ℕ} (hnd : n ≤ d)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin d, (if h : k.val < n then x ⟨k.val, h⟩ else 0) *
      (if h : k.val < n then y ⟨k.val, h⟩ else 0)) = ⟪x, y⟫_ℝ := by
  classical
  let e : Fin n ↪ Fin d := Fin.castLEEmb hnd
  let F (k : Fin d) := (if h : k.val < n then x ⟨k.val, h⟩ else 0) *
    (if h : k.val < n then y ⟨k.val, h⟩ else 0)
  have hmap : Fintype.card (Fin n) = n := Fintype.card_fin n
  calc
    _ = ∑ k ∈ Finset.univ.map e, F k := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      have hn : ¬ k.val < n := by
        intro h
        apply hk
        exact Finset.mem_map.mpr ⟨⟨k.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hn]
    _ = ∑ k : Fin n, F (e k) := Finset.sum_map _ _ _
    _ = ∑ k : Fin n, x k * y k := by
      apply Finset.sum_congr rfl
      intro k _
      simp [F, e, Fin.castLEEmb, k.isLt]
    _ = _ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_comm]

set_option maxHeartbeats 1000000 in
/-- For an admissible chordal gain, any balanced finite dual field of mass at most one
admits a spherical trace representation with the zeroth and second moment bounds. -/
theorem exists_spherical_trace_data {d : ℕ} (hd : 2 ≤ d) (hdX : Module.finrank ℝ X = d)
    {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w →
      ‖g u v + g v w - g u w‖ ≤ 1)
    (s t : I → V) (hedge : ∀ i, G.Adj (s i) (t i))
    (φ : I → X →L[ℝ] ℝ) (hmass : ∑ i, ‖φ i‖ ≤ 1)
    (hbal : ∀ a : V → X, ∑ i, φ i (a (s i) - a (t i)) = 0) :
    ∃ (u : I → Fin d → ℝ) (ν : I → ℝ) (R : I → I → ℝ),
      (∀ i, 0 ≤ ν i) ∧ (∀ i, (∑ k, u i k * u i k) = 1) ∧
      (∀ i j, |R i j| ≤ 1) ∧
      (∑ i, ν i)^2 ≤ (d : ℝ) ∧
      (∑ i, ∑ j, ν i * ν j * (∑ k, u i k * u j k)^2) ≤ 1 ∧
      (∑ i, φ i (g (s i) (t i))) = ∑ i, ∑ j, ν i * ν j * R i j * (∑ k, u i k * u j k)
      ∧ ∃ (n : ℕ) (p : X →ₗ[ℝ] (Fin d → ℝ)) (radial : I → ℝ) (a : I → V → ℝ),
        n ≤ d ∧ (∀ j, 0 ≤ radial j) ∧
        (∀ j, ν j = ‖φ j‖ * radial j) ∧
        (∑ j, ‖φ j‖ * (radial j)^2) = (n : ℝ) ∧
        (n = d → ∀ x : Fin d → ℝ,
          (∑ j, ‖φ j‖ * (radial j)^2 * (∑ k, u j k * x k)^2) = ∑ k, (x k)^2) ∧
        (∀ j v w, G.Adj v w →
          |(∑ k, radial j * u j k * p (g v w) k) + a j v - a j w| ≤ 1) ∧
        (∀ i j, R i j = (∑ k, radial j * u j k * p (g (s i) (t i)) k) +
          a j (s i) - a j (t i)) ∧
        (∀ b : V → Fin d → ℝ, (∑ i, ∑ k, ν i * u i k * (b (s i) k - b (t i) k)) = 0) ∧
        (∀ i x, φ i x = ∑ k, ν i * u i k * p x k) := by
  classical
  let μ (i : I) := ‖φ i‖
  have hμ (i : I) : 0 ≤ μ i := norm_nonneg _
  let f (i : I) := (μ i)⁻¹ • φ i
  have hf (i : I) : ‖f i‖ ≤ 1 := by
    by_cases h : μ i = 0
    · simp [f, h]
    · simp [f, norm_smul, μ]
      have hn : ‖φ i‖ ≠ 0 := h
      simp [hn]
  have hφ (i : I) : μ i • f i = φ i := by
    by_cases h : μ i = 0
    · have hzero : φ i = 0 := norm_eq_zero.mp h
      simp [h, hzero]
    · simp [f, smul_smul, mul_inv_cancel₀ h]
  have hφ_apply (i : I) (x : X) : μ i * f i x = φ i x := by
    simpa using congrArg (fun F : X →L[ℝ] ℝ => F x) (hφ i)
  have hex (j : I) : ∃ a : V → ℝ, ∀ v w, G.Adj v w →
      |f j (g v w) + a v - a w| ≤ 1 := by
    obtain ⟨a, ha⟩ := CirclePowerPath.exists_scalar_fit hG (fun v w => f j (g v w))
      (fun v w hvw => by rw [hrev v w hvw, map_neg]) zero_le_one (fun v w x hvw hwx hvx => by
        rw [← map_add, ← map_sub]
        exact ((f j).le_opNorm _).trans (by nlinarith [hf j, htri v w x hvw hwx hvx, norm_nonneg (f j), norm_nonneg (g v w + g w x - g v x)]))
    exact ⟨a, fun v w hvw => by convert ha v w hvw using 2; ring⟩
  choose a ha using hex
  let R (i j : I) := f j (g (s i) (t i)) + a j (s i) - a j (t i)
  have hR (i j : I) : |R i j| ≤ 1 := ha j (s i) (t i) (hedge i)
  let E : X →ₗ[ℝ] EuclideanSpace ℝ I :=
    ((WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toLinearMap).comp
      (LinearMap.pi fun i => Real.sqrt (μ i) • (f i).toLinearMap)
  have hE (x : X) (i : I) : E x i = Real.sqrt (μ i) * f i x := rfl
  let W := LinearMap.range E
  let P (i : I) : W := W.orthogonalProjectionOnto (EuclideanSpace.single i 1)
  have hP (i : I) (z : W) : ⟪P i, z⟫_ℝ = (z : EuclideanSpace ℝ I) i := by
    simp [P, EuclideanSpace.inner_single_left]
  have hParseval (z : W) : (∑ i, ⟪z, P i⟫_ℝ ^ 2) = ‖z‖ ^ 2 := by
    simp_rw [← real_inner_comm z, hP]
    exact (EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ I)).symm
  have hproj_row (x : X) (i : I) :
      E x i = ∑ j, ⟪P i, P j⟫_ℝ * E x j := by
    let y : W := ⟨E x, ⟨x, rfl⟩⟩
    calc
      _ = ⟪P i, y⟫_ℝ := (hP i y).symm
      _ = ⟪(P i : EuclideanSpace ℝ I), (y : EuclideanSpace ℝ I)⟫_ℝ := rfl
      _ = _ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        rw [← real_inner_comm (P i), hP]
        simp [y, mul_comm]
  have hp_ex (j : I) : ∃ x : X, E x = (P j : EuclideanSpace ℝ I) := (P j).property
  choose x hx using hp_ex
  have hcoef (i j : I) : Real.sqrt (μ i) * ⟪P i, P j⟫_ℝ = φ i (x j) := by
    rw [hP, ← hx, hE, ← mul_assoc, Real.mul_self_sqrt (hμ i), hφ_apply]
  have hcancel (j : I) :
      ∑ i, Real.sqrt (μ i) * ⟪P i, P j⟫_ℝ * (a j (s i) - a j (t i)) = 0 := by
    simp_rw [hcoef]
    have hh := hbal (fun v => a j v • x j)
    simp only [map_sub, map_smul, smul_eq_mul] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htrace : (∑ i, φ i (g (s i) (t i))) =
      ∑ i, ∑ j, Real.sqrt (μ i) * Real.sqrt (μ j) * R i j * ⟪P i, P j⟫_ℝ := by
    calc
      _ = ∑ i, Real.sqrt (μ i) * E (g (s i) (t i)) i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hE, ← mul_assoc, Real.mul_self_sqrt (hμ i), hφ_apply]
      _ = ∑ i, ∑ j, Real.sqrt (μ i) * Real.sqrt (μ j) * f j (g (s i) (t i)) * ⟪P i, P j⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hproj_row, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hE]
        ring
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => Real.sqrt (μ i) * Real.sqrt (μ j) * R i j * ⟪P i, P j⟫_ℝ)]
        apply Finset.sum_congr rfl
        intro j _
        have he (i : I) : Real.sqrt (μ i) * Real.sqrt (μ j) * R i j * ⟪P i, P j⟫_ℝ =
            Real.sqrt (μ i) * Real.sqrt (μ j) * f j (g (s i) (t i)) * ⟪P i, P j⟫_ℝ +
            (Real.sqrt (μ i) * ⟪P i, P j⟫_ℝ * (a j (s i) - a j (t i))) * Real.sqrt (μ j) := by
          simp only [R]
          ring
        simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, hcancel, zero_mul, add_zero]
  let b := stdOrthonormalBasis ℝ W
  let n := Module.finrank ℝ W
  have hnd : n ≤ d := E.finrank_range_le.trans_eq hdX
  have hsumP : ∑ i, ‖P i‖ ^ 2 = (n : ℝ) := by
    calc
      _ = ∑ i, ∑ k : Fin n, (b.repr (P i) k)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map]
      _ = ∑ k : Fin n, ∑ i, ((b k : W) : EuclideanSpace ℝ I) i ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp_rw [b.repr_apply_apply, ← real_inner_comm (b k), hP]
      _ = ∑ k : Fin n, ‖b k‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        exact (EuclideanSpace.real_norm_sq_eq ((b k : W) : EuclideanSpace ℝ I)).symm
      _ = (n : ℝ) := by simp
  let lam (i : I) := ‖P i‖
  let v (i : I) : W := (lam i)⁻¹ • P i
  let ν (i : I) := Real.sqrt (μ i) * lam i
  have hlam (i : I) : 0 ≤ lam i := norm_nonneg _
  have hν (i : I) : 0 ≤ ν i := mul_nonneg (Real.sqrt_nonneg _) (hlam i)
  have hnormv (i : I) (hi : lam i ≠ 0) : ‖v i‖ = 1 := by
    change ‖(lam i)⁻¹ • P i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hlam i))]
    exact inv_mul_cancel₀ hi
  have hnormv_le (i : I) : ‖v i‖ ≤ 1 := by
    by_cases hi : lam i = 0
    · simp [v, hi]
    · rw [hnormv i hi]
  have hvP (i : I) : lam i • v i = P i := by
    by_cases hi : lam i = 0
    · have hz : P i = 0 := norm_eq_zero.mp hi
      simp [hi, hz]
    · simp [v, smul_smul, mul_inv_cancel₀ hi]
  have hν0 : (∑ i, ν i)^2 ≤ (d : ℝ) := by
    calc
      _ ≤ (∑ i, Real.sqrt (μ i)^2) * (∑ i, lam i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, μ i) * (n : ℝ) := by
        simp_rw [Real.sq_sqrt (hμ _)]
        rw [show (∑ i, lam i ^ 2) = (n : ℝ) from hsumP]
      _ ≤ (1 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ (d : ℝ) := by simpa using (show (n : ℝ) ≤ (d : ℝ) by exact_mod_cast hnd)
  have hrows (i : I) : ∑ j, lam j ^ 2 * ⟪v i, v j⟫_ℝ ^ 2 ≤ 1 := by
    have hp (j : I) : lam j ^ 2 * ⟪v i, v j⟫_ℝ ^ 2 = ⟪v i, P j⟫_ℝ ^ 2 := by
      calc
        _ = (lam j * ⟪v i, v j⟫_ℝ)^2 := (mul_pow _ _ _).symm
        _ = ⟪v i, lam j • v j⟫_ℝ ^ 2 :=
          congrArg (fun r : ℝ => r^2) (real_inner_smul_right (v i) (v j) (lam j)).symm
        _ = _ := congrArg (fun z : W => ⟪v i, z⟫_ℝ ^ 2) (hvP j)
    simp_rw [hp, hParseval]
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hnormv_le i)
  have hν2 : (∑ i, ∑ j, ν i * ν j * ⟪v i, v j⟫_ℝ ^ 2) ≤ 1 := by
    have hpoint (i j : I) : ν i * ν j ≤ (μ i * lam j ^ 2 + μ j * lam i ^ 2) / 2 := by
      dsimp [ν]
      nlinarith [sq_nonneg (Real.sqrt (μ i) * lam j - Real.sqrt (μ j) * lam i),
        Real.sq_sqrt (hμ i), Real.sq_sqrt (hμ j)]
    have hsum : (∑ i, ∑ j, μ i * lam j^2 * ⟪v i, v j⟫_ℝ ^ 2) ≤ 1 := by
      calc
        _ = ∑ i, μ i * ∑ j, lam j ^ 2 * ⟪v i, v j⟫_ℝ ^ 2 := by
          simp_rw [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i, μ i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i) (hμ i)
        _ ≤ 1 := by simpa using hmass
    calc
      _ ≤ ∑ i, ∑ j, ((μ i * lam j ^ 2 + μ j * lam i ^ 2) / 2) * ⟪v i, v j⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hpoint i j) (sq_nonneg _)
      _ = ((∑ i, ∑ j, μ i * lam j^2 * ⟪v i, v j⟫_ℝ ^ 2) +
          (∑ i, ∑ j, μ j * lam i^2 * ⟪v i, v j⟫_ℝ ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ 1 := by
        have heq : (∑ i, ∑ j, μ j * lam i^2 * ⟪v i, v j⟫_ℝ ^ 2) =
            ∑ i, ∑ j, μ i * lam j^2 * ⟪v i, v j⟫_ℝ ^ 2 := by
          rw [Finset.sum_comm (f := fun i j => μ j * lam i^2 * ⟪v i, v j⟫_ℝ ^ 2)]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [real_inner_comm (v i) (v j)]
        rw [heq]
        linarith
  let k₀ : Fin d := ⟨0, by omega⟩
  let u (i : I) (k : Fin d) : ℝ := if lam i = 0 then (if k = k₀ then 1 else 0)
      else if h : k.val < n then b.repr (v i) ⟨k.val, h⟩ else 0
  have hup (i j : I) (hi : lam i ≠ 0) (hj : lam j ≠ 0) :
      (∑ k, u i k * u j k) = ⟪v i, v j⟫_ℝ := by
    simpa only [u, ite_eq_right hi, ite_eq_right hj, b.repr.inner_map_map] using padded_inner hnd (b.repr (v i)) (b.repr (v j))
  have hu (i : I) : (∑ k, u i k * u i k) = 1 := by
    by_cases hi : lam i = 0
    · simp [u, hi, k₀]
    · rw [hup i i hi hi, real_inner_self_eq_norm_sq, hnormv i hi]
      norm_num
  have hreplace2 (i j : I) : ν i * ν j * (∑ k, u i k * u j k)^2 =
      ν i * ν j * ⟪v i, v j⟫_ℝ ^ 2 := by
    by_cases hi : lam i = 0
    · simp [ν, hi]
    by_cases hj : lam j = 0
    · simp [ν, hj]
    rw [hup i j hi hj]
  refine ⟨u, ν, R, hν, hu, hR, hν0, ?_, ?_, ?_⟩
  · simp_rw [hreplace2]
    exact hν2
  · rw [htrace]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : lam i = 0
    · have hz : P i = 0 := norm_eq_zero.mp hi
      simp [ν, hi, hz]
    by_cases hj : lam j = 0
    · have hz : P j = 0 := norm_eq_zero.mp hj
      simp [ν, hj, hz]
    rw [hup i j hi hj]
    have hinner : ⟪P i, P j⟫_ℝ = lam i * (lam j * ⟪v i, v j⟫_ℝ) := by
      calc
        _ = ⟪lam i • v i, lam j • v j⟫_ℝ := by
          have he := congrArg₂ (fun z w : W => ⟪z, w⟫_ℝ) (hvP i) (hvP j)
          exact he.symm
        _ = lam i * ⟪v i, lam j • v j⟫_ℝ := real_inner_smul_left (v i) (lam j • v j) (lam i)
        _ = _ := congrArg (fun r : ℝ => lam i * r) (real_inner_smul_right (v i) (v j) (lam j))
    rw [hinner]
    simp only [ν]
    ring

  · let primal (x : X) : W := ⟨E x, ⟨x, rfl⟩⟩
    let p : X →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun x k => if h : k.val < n then b.repr (primal x) ⟨k.val, h⟩ else 0
        map_add' := by
          intro x y
          funext k
          by_cases hk : k.val < n
          · have he : primal (x + y) = primal x + primal y := by
              apply Subtype.ext
              exact E.map_add x y
            simp [Pi.add_apply, he, hk]
          · simp [Pi.add_apply, hk]
        map_smul' := by
          intro a x
          funext k
          by_cases hk : k.val < n
          · have he : primal (a • x) = a • primal x := by
              apply Subtype.ext
              exact E.map_smul a x
            simp [Pi.smul_apply, he, hk]
          · simp [Pi.smul_apply, hk] }
    let radial (i : I) : ℝ := lam i / Real.sqrt (μ i)
    have hmuZero (i : I) (hi : μ i = 0) : P i = 0 := by
      have hx : ⟪P i, P i⟫_ℝ = 0 := by
        rw [hP, ← hx, hE, hi, Real.sqrt_zero, zero_mul]
      exact inner_self_eq_zero.mp hx
    have hpad (i : I) (x : X) (hi : lam i ≠ 0) :
        (∑ k, u i k * p x k) = ⟪v i, primal x⟫_ℝ := by
      simpa only [u, p, ite_eq_right hi, LinearMap.coe_mk, AddHom.coe_mk, b.repr.inner_map_map]
        using padded_inner hnd (b.repr (v i)) (b.repr (primal x))
    have hrad (i : I) (x : X) :
        (∑ k, radial i * u i k * p x k) = f i x := by
      by_cases hμi : μ i = 0
      · simp [radial, hμi, f]
      have hsqrt : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hμ i) (Ne.symm hμi))).ne'
      by_cases hi : lam i = 0
      · have hPi : P i = 0 := norm_eq_zero.mp hi
        have he := hP i (primal x)
        simp only [hPi, inner_zero_left] at he
        change (0 : ℝ) = E x i at he
        rw [hE] at he
        have hf0 : f i x = 0 := (mul_eq_zero.mp he.symm).resolve_left hsqrt
        simp [radial, hi, hf0]
      calc
        _ = radial i * (∑ k, u i k * p x k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = (Real.sqrt (μ i))⁻¹ * ⟪P i, primal x⟫_ℝ := by
          rw [hpad i x hi, ← hvP i, real_inner_smul_left (v i) (primal x) (lam i)]
          dsimp only [radial]
          ring
        _ = _ := by
          rw [hP]
          change (Real.sqrt (μ i))⁻¹ * (E x i) = _
          rw [hE, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
    have hν' (i : I) : ν i = μ i * radial i := by
      by_cases hi : μ i = 0
      · simp [ν, hi]
      have hsqrt : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hμ i) (Ne.symm hi))).ne'
      dsimp only [ν, radial]
      rw [← mul_div_assoc]
      apply (eq_div_iff hsqrt).mpr
      calc
        _ = (Real.sqrt (μ i) * Real.sqrt (μ i)) * lam i := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hμ i)]
    have hradialSq (i : I) : μ i * (radial i)^2 = (lam i)^2 := by
      by_cases hi : μ i = 0
      · have hli : lam i = 0 := by rw [show lam i = ‖P i‖ from rfl, hmuZero i hi, norm_zero]
        simp [hi, hli]
      dsimp only [radial]
      rw [div_pow, Real.sq_sqrt (hμ i)]
      field_simp
    have hdual (i : I) (x : X) : φ i x = ∑ k, ν i * u i k * p x k := by
      rw [hν' i, ← hφ_apply, ← hrad i x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hdualBal (B : V → Fin d → ℝ) :
        (∑ i, ∑ k, ν i * u i k * (B (s i) k - B (t i) k)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val < n
      · obtain ⟨y, hy⟩ := (b ⟨k.val, hk⟩).property
        have he (i : I) : ν i * u i k = φ i y := by
          by_cases hn : lam i = 0
          · have hPz : P i = 0 := norm_eq_zero.mp hn
            have hz := hP i (b ⟨k.val, hk⟩)
            simp only [hPz, inner_zero_left] at hz
            rw [← hy, hE] at hz
            have hμf0 : μ i * f i y = 0 := by
              rw [← Real.mul_self_sqrt (hμ i), mul_assoc, ← hz, mul_zero]
            rw [← hφ_apply, hμf0]
            simp [ν, hn]
          · have hz : (b.repr (P i)) ⟨k.val, hk⟩ = (E y) i := by
              rw [b.repr_apply_apply, ← real_inner_comm, hP, hy]
            simp only [u, ite_eq_right hn, dite_eq_left hk, ν]
            have hmul : lam i * (b.repr (v i)) ⟨k.val, hk⟩ = (b.repr (P i)) ⟨k.val, hk⟩ := by
              simpa using congrArg (fun z : W => b.repr z ⟨k.val, hk⟩) (hvP i)
            rw [mul_assoc, hmul, hz, hE, ← mul_assoc, Real.mul_self_sqrt (hμ i), hφ_apply]
        simp_rw [he]
        have hB := hbal (fun z => B z k • y)
        simp only [map_sub, map_smul, smul_eq_mul] at hB
        convert hB using 1
        exact Finset.sum_congr rfl fun i _ => by ring
      · apply Finset.sum_eq_zero
        intro i _
        by_cases hi : lam i = 0
        · simp [ν, hi]
        · simp [u, hi, hk]
    have hParseval' (hn : n = d) (z : Fin d → ℝ) :
        (∑ j, μ j * (radial j)^2 * (∑ k, u j k * z k)^2) = ∑ k, (z k)^2 := by
      let z' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => z (Fin.cast hn k))
      have hz' (k : Fin d) : (if h : k.val < n then z' ⟨k.val, h⟩ else 0) = z k := by
        have h : k.val < n := hn ▸ k.isLt
        simp only [dite_eq_left h, z']
        exact congrArg z (Fin.ext rfl)
      let y : W := b.repr.symm z'
      have hrow (j : I) :
          μ j * (radial j)^2 * (∑ k, u j k * z k)^2 = ⟪y, P j⟫_ℝ ^ 2 := by
        rw [hradialSq]
        by_cases hj : lam j = 0
        · have hpz : P j = 0 := norm_eq_zero.mp hj
          simp [hj, hpz]
        have hd : (∑ k, u j k * z k) = ⟪v j, y⟫_ℝ := by
          have hh := padded_inner hnd (b.repr (v j)) z'
          simp_rw [hz'] at hh
          simpa only [u, ite_eq_right hj, show z' = b.repr y by simp [y],
            b.repr.inner_map_map] using hh
        rw [hd, ← hvP, real_inner_smul_right y (v j) (lam j), real_inner_comm (v j) y, mul_pow]
      simp_rw [hrow, hParseval, ← b.repr.norm_map y, show b.repr y = z' by simp [y],
        EuclideanSpace.real_norm_sq_eq]
      exact (Fin.castOrderIso hn).toEquiv.sum_comp (fun k => z k ^ 2)
    refine ⟨n, p, radial, a, hnd, fun i => div_nonneg (hlam i) (Real.sqrt_nonneg _),
      hν', ?_, ?_, ?_, ?_, hdualBal, hdual⟩
    · change (∑ j, μ j * (radial j) ^ 2) = _
      simp_rw [hradialSq]
      exact hsumP
    · exact hParseval'
    · intro i v w hvw
      rw [hrad]
      exact ha i v w hvw
    · intro i j
      rw [hrad]

/-- For an admissible chordal gain, any balanced finite dual field of mass at most one
admits a spherical trace representation with the zeroth and second moment bounds. -/
theorem exists_spherical_trace {d : ℕ} (hd : 2 ≤ d) (hdX : Module.finrank ℝ X = d)
    {G : SimpleGraph V} (hG : G.IsChordal) (g : V → V → X)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w →
      ‖g u v + g v w - g u w‖ ≤ 1)
    (s t : I → V) (hedge : ∀ i, G.Adj (s i) (t i))
    (φ : I → X →L[ℝ] ℝ) (hmass : ∑ i, ‖φ i‖ ≤ 1)
    (hbal : ∀ a : V → X, ∑ i, φ i (a (s i) - a (t i)) = 0) :
    ∃ (u : I → Fin d → ℝ) (ν : I → ℝ) (R : I → I → ℝ),
      (∀ i, 0 ≤ ν i) ∧ (∀ i, (∑ k, u i k * u i k) = 1) ∧
      (∀ i j, |R i j| ≤ 1) ∧
      (∑ i, ν i)^2 ≤ (d : ℝ) ∧
      (∑ i, ∑ j, ν i * ν j * (∑ k, u i k * u j k)^2) ≤ 1 ∧
      (∑ i, φ i (g (s i) (t i))) = ∑ i, ∑ j, ν i * ν j * R i j * (∑ k, u i k * u j k) := by
  obtain ⟨u, ν, R, hν, hu, hR, h0, h2, htrace, _⟩ :=
    exists_spherical_trace_data hd hdX hG g hrev htri s t hedge φ hmass hbal
  exact ⟨u, ν, R, hν, hu, hR, h0, h2, htrace⟩

#print axioms exists_spherical_trace_data

end KLLChordalGap
