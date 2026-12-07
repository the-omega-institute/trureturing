/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/Covariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Square-root singular-value bound for real response factorizations. -/

import D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormExterior
import D5.S3.Quantum.Measurement.ProjectiveSimulation.Qubit

/-! The finite Schatten step for the factorization in Proposition IV.1. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace Kronecker
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormSpectral
open D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormExterior

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation

private theorem schatten_complexification {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm (A.map Complex.ofReal) p =
      (∑ i : Fin n, A.toEuclideanLin.singularValues i ^ p) ^ (1/p) := by
  rw [schattenNorm_eq_sum_singularValues_rpow _ hp, sum_singularValues_rpow_eq_sum_sorted]
  simp only [sorted_singularValues_ofReal]
  congr 1
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i => rfl

private theorem schatten_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    schattenNorm (A.map Complex.ofReal) 1 = traceNorm A := by
  rw [schatten_complexification _ zero_lt_one, traceNorm_eq_native_sum]
  simp

/-- The sum of square roots of real singular values obeys the finite product bound. -/
private theorem sqrt_singular_sum_sq_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, Real.sqrt ((A * B).toEuclideanLin.singularValues i)) ^ 2 ≤
      traceNorm A * traceNorm B := by
  have h := schattenNorm_mul_le (A.map Complex.ofReal) (B.map Complex.ofReal)
    (r := (1/2 : ℝ)) (p := 1) (q := 1) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
  have hmap : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := algebraMap ℝ ℂ) (L := A) (M := B)
  rw [← hmap,
    schatten_complexification _ (by norm_num), schatten_one, schatten_one] at h
  simpa only [Real.sqrt_eq_rpow, show (1 : ℝ) / (1/2) = 2 by norm_num,
    Real.rpow_two] using h

private theorem traceNorm_middle_le {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ‖K‖ ≤ 1) : traceNorm (A * K) ≤ traceNorm A := by
  by_cases hn : n = 0
  · subst n
    simp [traceNorm_eq_native_sum]
  let U := A.map Complex.ofReal
  let V := K.map Complex.ofReal
  have hcard : 0 < Fintype.card (Fin n) := by simpa using Nat.pos_of_ne_zero hn
  have hmax : ∀ i, singularValuesSorted V i ≤ 1 := by
    intro i
    calc
      _ ≤ singularValuesSorted V ⟨0, hcard⟩ :=
        singularValuesSorted_antitone V (Nat.zero_le _)
      _ = ‖V‖ := (complex_opNorm_sorted V hcard).symm
      _ ≤ 1 := by simpa only [V, opNorm_ofReal] using hK
  have hsum := sum_rpow_singularValues_mul_le U V (r := 1) zero_lt_one
  simp only [Real.rpow_one] at hsum
  have hle : ∑ i, singularValuesSorted (U * V) i ≤ ∑ i, singularValuesSorted U i :=
    hsum.trans (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (singularValuesSorted_nonneg U i) (hmax i))
  have hmap : (A * K).map Complex.ofReal = U * V :=
    Matrix.map_mul (f := algebraMap ℝ ℂ) (L := A) (M := K)
  have htrace (M : Matrix (Fin n) (Fin n) ℝ) :
      traceNorm M = ∑ i, singularValuesSorted (M.map Complex.ofReal) i := by
    rw [traceNorm_eq_native_sum]
    simp only [sorted_singularValues_ofReal]
    exact (Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i => rfl).symm
  rwa [← hmap, ← htrace, ← htrace] at hle

/-- The Schatten factorization step with a Euclidean contraction in the middle. -/
private theorem sqrt_singular_sum_sq_le {n : ℕ} (A K C : Matrix (Fin n) (Fin n) ℝ)
    (hK : ‖K‖ ≤ 1) :
    (∑ i : Fin n, Real.sqrt ((A * K * C.transpose).toEuclideanLin.singularValues i)) ^ 2 ≤
      traceNorm A * traceNorm C := by
  calc
    _ ≤ traceNorm (A*K) * traceNorm C.transpose := sqrt_singular_sum_sq_mul_le _ _
    _ = traceNorm (A*K) * traceNorm C := by rw [traceNorm_transpose]
    _ ≤ _ := mul_le_mul_of_nonneg_right (traceNorm_middle_le A K hK)
      (D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_nonneg _)

open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B scalarB)
open D5.S3.Quantum.QuantumChannels.NuclearNormAdditivity (weightedOuter traceNorm_weightedOuter_le)

private def covBilin (ρ : DensityState QubitPair) : Qubit →ₗ[ℝ] Qubit →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A C => joint ρ A C - joint ρ A 1 * joint ρ 1 C)
    (by intros; change _ = _; simp [joint, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add]; ring)
    (by intros; change _ = _; simp [joint, Matrix.smul_kronecker, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul]; ring)
    (by intros; change _ = _; simp [joint, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add]; ring)
    (by intros; change _ = _; simp [joint, Matrix.kronecker_smul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul]; ring)

private theorem covBilin_left_one (ρ : DensityState QubitPair) (C : Qubit) :
    covBilin ρ 1 C = 0 := by
  change joint ρ 1 C - joint ρ 1 1 * joint ρ 1 C = 0
  have h : joint ρ 1 1 = 1 := by
    unfold joint
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    exact congrArg Complex.re ρ.trace_eq_one
  simp [h]

private theorem covBilin_right_one (ρ : DensityState QubitPair) (A : Qubit) :
    covBilin ρ A 1 = 0 := by
  change joint ρ A 1 - joint ρ A 1 * joint ρ 1 1 = 0
  have h : joint ρ 1 1 = 1 := by
    unfold joint
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    exact congrArg Complex.re ρ.trace_eq_one
  simp [h]

private def pauliCov (ρ : DensityState QubitPair) : Bloch →ₗ[ℝ] Bloch →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => covBilin ρ (blochLinear u) (blochLinear w))
    (by intros; simp [LinearMap.add_apply])
    (by intros; simp [LinearMap.smul_apply])
    (by intros; simp)
    (by intros; simp)

private def axes : OrthonormalBasis (Fin 3) ℝ Bloch := EuclideanSpace.basisFun _ _

private theorem axes_expand (x : Bloch) : ∑ i, x i • axes i = x := by
  simpa [axes, EuclideanSpace.basisFun_repr] using axes.sum_repr x

private def centeredMatrix (ρ : DensityState QubitPair) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => pauliCov ρ (axes i) (axes j)

private theorem pauliCov_matrix (ρ : DensityState QubitPair) (u w : Bloch) :
    pauliCov ρ u w = ∑ i, ∑ j, u i * centeredMatrix ρ i j * w j := by
  conv_lhs =>
    rw [← axes_expand u, ← axes_expand w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold centeredMatrix
    ring

private theorem centeredMatrix_norm (ρ : DensityState QubitPair) :
    ‖centeredMatrix ρ‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply (Matrix.toEuclideanCLM.toFun (centeredMatrix ρ)).opNorm_le_bound zero_le_one
  intro w
  simp only [one_mul]
  let u := Matrix.toEuclideanCLM.toFun (centeredMatrix ρ) w
  have he : pauliCov ρ u w = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      pauliCov_matrix]
    have hu : u.ofLp = (centeredMatrix ρ).mulVec w.ofLp :=
      Matrix.ofLp_toEuclideanCLM _ _
    conv_rhs => arg 1; rw [hu]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h : |pauliCov ρ u w| ≤ ‖u‖ * ‖w‖ := centered_pauli_bound ρ u w
  rw [he, abs_of_nonneg (sq_nonneg _)] at h
  change ‖u‖ ≤ ‖w‖
  by_contra! hn
  have hp := mul_pos (lt_of_le_of_lt (norm_nonneg w) hn) (sub_pos.mpr hn)
  nlinarith only [h, hp]

variable {Ω : Type*} [Fintype Ω]

private theorem convex_mean_dist (x : Ω → Bloch) (p q : Ω → ℝ) (D : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hp' : ∑ s, p s = 1) (hq' : ∑ s, q s = 1)
    (hD : ∀ s t, ‖x s - x t‖ ≤ D) :
    ‖(∑ s, p s • x s) - ∑ t, q t • x t‖ ≤ D := by
  have he : (∑ s, ∑ t, (p s * q t) • (x s - x t)) =
      (∑ s, p s • x s) - ∑ t, q t • x t := by
    simp only [mul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul, hp', hq', one_smul]
  rw [← he]
  calc
    _ ≤ ∑ s, ‖∑ t, (p s * q t) • (x s - x t)‖ := norm_sum_le _ _
    _ ≤ ∑ s, ∑ t, (p s * q t) * D := by
      apply Finset.sum_le_sum
      intro s _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp _) (hq _))]
      exact mul_le_mul_of_nonneg_left (hD _ _) (mul_nonneg (hp _) (hq _))
    _ = D := by simp [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp', hq']

private theorem encoded_response (x : Ω → Bloch) (D : ℝ)
    (hd : ∀ s t, ‖x s - x t‖ ≤ D) (A : Ω → Qubit) (hA : Simulable A) :
    ∃ (c : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ),
      traceNorm R ≤ D / 2 ∧
      ∀ i, (∑ s, x s i • A s) = c i • (1 : Qubit) + B (WithLp.toLp 2 (R i)) := by
  obtain ⟨r, w, m, p, hw, hs, hm, hp, hp', hA⟩ := hA
  let μ (j : Fin r) (b : Bool) : Bloch := ∑ s, p j b s • x s
  let d (j : Fin r) : Bloch := (1/2 : ℝ) • (μ j true - μ j false)
  let c (i : Fin 3) := ∑ j, w j * ((μ j true i + μ j false i) / 2)
  let R := weightedOuter d m w
  refine ⟨c, R, ?_, ?_⟩
  · calc
      traceNorm R ≤ ∑ j, w j * ‖d j‖ * ‖m j‖ :=
        traceNorm_weightedOuter_le _ _ _ hw
      _ ≤ ∑ j, w j * (D / 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hm, mul_one, show ‖d j‖ = ‖μ j true - μ j false‖ / 2 by
          simp [d, norm_smul]; ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (convex_mean_dist x _ _ D (hp j true)
            (hp j false) (hp' j true) (hp' j false) hd) (by norm_num)) (hw j)
      _ = D / 2 := by rw [← Finset.sum_mul, hs, one_mul]
  · intro i
    let ev := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
    have hμ (j : Fin r) (b : Bool) : μ j b i = ∑ s, p j b s * x s i := by
      change ev (∑ s, p j b s • x s) = _
      simp [ev]
    have hb (j : Fin r) :
        (∑ b, (w j * μ j b i : ℝ) • projector (m j) b) =
          (w j * ((μ j true i + μ j false i) / 2) : ℝ) • (1 : Qubit) +
            blochLinear ((w j * d j i : ℝ) • m j) := by
      have hc : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
      have hr (a : Bloch) : ((1 / 2 : ℂ) • scalarB 1 a) =
          (1 / 2 : ℝ) • ((1 : Qubit) + B a) := by
        change _ = _
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        simp [hc, scalarB]
      simp only [Fintype.sum_bool, projector, ite_true, Bool.false_eq_true, ite_false, hr,
        LinearMap.map_smul, smul_add, smul_smul, d, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      change _ = _ + (_ : ℝ) • B (m j)
      have hneg : B (-m j) = -B (m j) := blochLinear.map_neg _
      rw [hneg, smul_neg]
      module
    have hrow : WithLp.toLp 2 (R i) = ∑ j, (w j * d j i : ℝ) • m j := by
      ext k
      let ev' := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k
      change R i k = ev' _
      simp only [R, weightedOuter, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, map_sum, LinearMap.map_smul, ev', PiLp.projₗ_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum : (∑ s, x s i • A s) =
        ∑ j, ∑ b, (w j * μ j b i : ℝ) • projector (m j) b := by
      simp_rw [hA, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [hμ, Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      ring
    rw [hsum, hrow]
    simp only [hb, Finset.sum_add_distrib, ← Finset.sum_smul, ← map_sum]
    rfl

/-- The observed encoded covariance in Proposition IV.1. -/
def outcomeCovariance (x : Ω → Bloch) (P : Ω → Ω → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ s, ∑ t, (P s t - (∑ b, P s b) * (∑ a, P a t)) * x s i * x t j

private theorem simulable_sum (A : Ω → Qubit) (hA : Simulable A) : ∑ s, A s = 1 := by
  obtain ⟨r,w,m,p,_,hs,hm,_,hp,h⟩ := hA
  simp_rw [h]
  rw [Finset.sum_comm]
  have hbranch (j : Fin r) :
      ∑ s, ∑ b, (w j * p j b s : ℝ) • projector (m j) b = w j • (1 : Qubit) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum, hp, mul_one, ← Finset.smul_sum]
    rw [Fintype.sum_bool, add_comm]
    rw [(projector_pair _ (hm j)).2]
  simp only [hbranch, ← Finset.sum_smul, hs, one_smul]

private theorem observed_eq (x : Ω → Bloch) (ρ : DensityState QubitPair)
    (A C : Ω → Qubit) (hA : ∑ s, A s = 1) (hC : ∑ t, C t = 1)
    (i j : Fin 3) :
    outcomeCovariance x (fun s t => joint ρ (A s) (C t)) i j =
      covBilin ρ (∑ s, x s i • A s) (∑ t, x t j • C t) := by
  let F : Qubit →ₗ[ℝ] Qubit →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (joint ρ)
      (by intros; simp [joint, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add])
      (by intros; simp [joint, Matrix.smul_kronecker, Matrix.trace_smul, Complex.real_smul])
      (by intros; simp [joint, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add])
      (by intros; simp [joint, Matrix.kronecker_smul, Matrix.trace_smul, Complex.real_smul])
  have ha (s : Ω) : ∑ b, joint ρ (A s) (C b) = joint ρ (A s) 1 := by
    change ∑ b, F (A s) (C b) = F (A s) 1
    rw [← map_sum, hC]
  have hc (t : Ω) : ∑ a, joint ρ (A a) (C t) = joint ρ 1 (C t) := by
    change ∑ a, F.flip (C t) (A a) = F.flip (C t) 1
    rw [← map_sum, hA]
  simp only [outcomeCovariance, ha, hc, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change _ = x s j * (x t i * (joint ρ (A t) (C s) -
    joint ρ (A t) 1 * joint ρ 1 (C s)))
  ring

/-- Proposition IV.1 for three-dimensional numerical encodings of any finite outcome set. -/
theorem projective_covariance_bound (x : Ω → Bloch) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ s t, ‖x s - x t‖ ≤ D) (P : Ω → Ω → ℝ) (hP : Realizable P) :
    (∑ i : Fin 3, Real.sqrt ((outcomeCovariance x P).toEuclideanLin.singularValues i)) ≤
      D / 2 := by
  obtain ⟨ρ, A, C, hA, hC, hP⟩ := hP
  obtain ⟨a, R, hR, ha⟩ := encoded_response x D hd A ((simulable_iff_general A).mpr hA)
  obtain ⟨b, S, hS, hb⟩ := encoded_response x D hd C ((simulable_iff_general C).mpr hC)
  have hΓ : outcomeCovariance x P = R * centeredMatrix ρ * S.transpose := by
    ext i j
    have hfun : P = fun s t => joint ρ (A s) (C t) := funext fun s => funext fun t => (hP s t).symm
    rw [hfun, observed_eq x ρ A C (simulable_sum A ((simulable_iff_general A).mpr hA))
      (simulable_sum C ((simulable_iff_general C).mpr hC)), ha, hb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      covBilin_left_one, covBilin_right_one, smul_zero, zero_add]
    change pauliCov ρ (WithLp.toLp 2 (R i)) (WithLp.toLp 2 (S j)) = _
    rw [pauliCov_matrix]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, PiLp.toLp_apply]
    rw [Finset.sum_comm]
  rw [hΓ]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp
  have hprod := mul_le_mul hR hS
    (D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_nonneg S) (by positivity : 0 ≤ D/2)
  exact (sqrt_singular_sum_sq_le R _ S (centeredMatrix_norm ρ)).trans
    (by simpa only [pow_two] using hprod)

end D5.S3.Quantum.Measurement.ProjectiveSimulation
