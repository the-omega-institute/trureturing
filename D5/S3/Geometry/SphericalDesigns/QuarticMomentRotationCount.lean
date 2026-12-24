/- GID: D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount
   generality: G
   mirror-B: D5/B/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Least numbers of directions in a quartic moment identity and of rotations erasing every quadrupole. -/

import D5.S3.Geometry.UnitQuaternions.SU2EulerCover
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.UnitaryGroup

set_option autoImplicit false

namespace D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount

open Matrix

/-! ### A quartic moment identity forces many directions -/

/-- Second-order polarisation of the quartic identity along two orthonormal vectors. -/
private theorem mixed_moment {n N : ℕ} {w : Fin N → ℝ} {v : Fin N → Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x, ∑ i, w i * (v i ⬝ᵥ x) ^ 4 = (x ⬝ᵥ x) * (x ⬝ᵥ B *ᵥ x))
    {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    ∑ i, w i * ((v i ⬝ᵥ a) ^ 2 * (v i ⬝ᵥ b) ^ 2) = (a ⬝ᵥ B *ᵥ a + b ⬝ᵥ B *ᵥ b) / 6 := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
  have key : 12 * ∑ i, w i * ((v i ⬝ᵥ a) ^ 2 * (v i ⬝ᵥ b) ^ 2) =
      ∑ i, w i * (v i ⬝ᵥ (a + b)) ^ 4 + ∑ i, w i * (v i ⬝ᵥ (a - b)) ^ 4 -
        2 * ∑ i, w i * (v i ⬝ᵥ a) ^ 4 - 2 * ∑ i, w i * (v i ⬝ᵥ b) ^ 4 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      dotProduct_add, dotProduct_sub]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, h, h, h] at key
  simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, mulVec_add,
    mulVec_sub, ha, hb, hab, hba] at key
  linarith

/-- A traceless symmetric form that vanishes on every direction is zero. -/
private theorem form_eq_zero {n N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {v : Fin N → Fin n → ℝ} (hv : ∃ i, v i ≠ 0) {B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x, ∑ i, w i * (v i ⬝ᵥ x) ^ 4 = (x ⬝ᵥ x) * (x ⬝ᵥ B *ᵥ x))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (htr : A.trace = 0)
    (hz : ∀ i, v i ⬝ᵥ A *ᵥ v i = 0) : A = 0 := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  let u : Fin n → Fin n → ℝ := fun j => (hH.eigenvectorBasis j).ofLp
  let l := hH.eigenvalues
  let β : Fin n → ℝ := fun j => u j ⬝ᵥ B *ᵥ u j
  have inner_eq (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  have hu (j k) : u j ⬝ᵥ u k = if j = k then 1 else 0 := by
    rw [← inner_eq]; exact orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k
  have parseval (x y : Fin n → ℝ) : ∑ j, (x ⬝ᵥ u j) * (u j ⬝ᵥ y) = x ⬝ᵥ y := by
    have := hH.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa only [inner_eq] using this
  have diag (x : Fin n → ℝ) : x ⬝ᵥ A *ᵥ x = ∑ j, l j * (x ⬝ᵥ u j) ^ 2 := by
    rw [← parseval]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : A *ᵥ u j = l j • u j := by simpa using hH.mulVec_eigenvectorBasis j
    have : u j ⬝ᵥ A *ᵥ x = l j * (x ⬝ᵥ u j) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, e, smul_dotProduct, smul_eq_mul,
        dotProduct_comm]
    rw [this]; ring
  have hβ (j) : ∑ i, w i * (v i ⬝ᵥ u j) ^ 4 = β j := by
    rw [h, show u j ⬝ᵥ u j = 1 by simp [hu], one_mul]
  have mixed {j k} (hjk : j ≠ k) :
      ∑ i, w i * ((v i ⬝ᵥ u j) ^ 2 * (v i ⬝ᵥ u k) ^ 2) = (β j + β k) / 6 :=
    mixed_moment h (by simp [hu]) (by simp [hu]) (by simp [hu, hjk])
  have nonneg (j) : 0 ≤ β j := by
    rw [← hβ]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by positivity)
  -- A direction with zero moment would annihilate all vectors `v i`.
  have pos (j) : 0 < β j := by
    refine (nonneg j).lt_of_ne' fun hj => ?_
    have orth {k} (hk : β k = 0) (i) : v i ⬝ᵥ u k = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw i).le (by positivity)).mp ((hβ k).trans hk) i (Finset.mem_univ i)
      simpa [(hw i).ne'] using this
    have all (k) : β k = 0 := by
      by_cases hjk : j = k
      · rw [← hjk, hj]
      · have := mixed hjk
        simp only [orth hj, hj] at this
        simp at this
        linarith
    obtain ⟨i, hi⟩ := hv
    refine hi (dotProduct_self_eq_zero.mp ?_)
    rw [← parseval]
    simp [orth (all _)]
  have hsum : ∑ j, l j = 0 := by
    have := hH.trace_eq_sum_eigenvalues
    simpa [htr] using this.symm
  have square : ∑ j, l j ^ 2 * β j = 0 := by
    have e1 : ∑ i, w i * (v i ⬝ᵥ A *ᵥ v i) ^ 2 =
        ∑ j, ∑ k, l j * l k * ∑ i, w i * ((v i ⬝ᵥ u j) ^ 2 * (v i ⬝ᵥ u k) ^ 2) := by
      have expand (i) : w i * (v i ⬝ᵥ A *ᵥ v i) ^ 2 =
          ∑ j, ∑ k, l j * l k * (w i * ((v i ⬝ᵥ u j) ^ 2 * (v i ⬝ᵥ u k) ^ 2)) := by
        rw [diag, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have e2 (j k) : l j * l k * ∑ i, w i * ((v i ⬝ᵥ u j) ^ 2 * (v i ⬝ᵥ u k) ^ 2) =
        (l j * β j) * l k / 6 + l j * (l k * β k) / 6 +
          if j = k then 2 / 3 * (l j ^ 2 * β j) else 0 := by
      split_ifs with hjk
      · subst hjk
        have : ∑ i, w i * ((v i ⬝ᵥ u j) ^ 2 * (v i ⬝ᵥ u j) ^ 2) = β j := by
          rw [← hβ]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      · rw [mixed hjk]; ring
    simp only [hz, e2, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e1
    simp at e1
    linarith
  have hl : hH.eigenvalues = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (sq_nonneg (l j)) (nonneg j)).mp square j (Finset.mem_univ j)
    simpa [(pos j).ne'] using this
  exact hH.eigenvalues_eq_zero_iff.mp hl

/-- If positively weighted fourth powers of `N` linear forms on `ℝⁿ`, not all zero, sum to the
squared norm times a quadratic form, then `N ≥ (n - 1) (n + 2) / 2`. -/
theorem quartic_moment_card {n N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (v : Fin N → Fin n → ℝ) (hv : ∃ i, v i ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x, ∑ i, w i * (v i ⬝ᵥ x) ^ 4 = (x ⬝ᵥ x) * (x ⬝ᵥ B *ᵥ x)) :
    (n - 1) * (n + 2) ≤ 2 * N := by
  let S : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun f => of fun i j => f s(i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] (Fin N → ℝ) × ℝ :=
    { toFun := fun f => (fun i => v i ⬝ᵥ S f *ᵥ v i, (S f).trace)
      map_add' := fun f g => by
        ext <;> simp [add_mulVec, dotProduct_add]
      map_smul' := fun c f => by
        ext <;> simp [smul_mulVec, dotProduct_smul] }
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun f hf => ?_
    have hf1 : (fun i => v i ⬝ᵥ S f *ᵥ v i) = 0 := congrArg Prod.fst hf
    have hf2 : (S f).trace = 0 := congrArg Prod.snd hf
    have hS : S f = 0 := form_eq_zero hw hv h
      (by ext i j; change f s(j, i) = f s(i, j); rw [Sym2.eq_swap]) hf2 (congrFun hf1)
    funext z
    induction z with
    | _ i j => exact congrFun (congrFun hS i) j
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel] at this
  have even : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
    Nat.two_mul_div_two_of_even (by rw [mul_comm]; exact Nat.even_mul_succ_self n)
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel] at this even ⊢
    nlinarith

/-! ### Rotations that erase every quadrupole -/

/-- The conjugation action of the quaternion `q` on the three imaginary directions. -/
private def turn (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3),
      2 * (q 1 * q 3 + q 0 * q 2);
    2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
      2 * (q 2 * q 3 - q 0 * q 1);
    2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1),
      q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- The quaternion product. -/
private def ham (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- The conjugate quaternion. -/
private def bar (q : Fin 4 → ℝ) : Fin 4 → ℝ := ![q 0, -q 1, -q 2, -q 3]

private theorem turn_ham (p q : Fin 4 → ℝ) : turn (ham p q) = turn p * turn q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, ham, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem turn_bar (q : Fin 4 → ℝ) : turn (bar q) = (turn q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, bar] <;> ring

private theorem ham_norm (p q : Fin 4 → ℝ) :
    ham p q ⬝ᵥ ham p q = (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
  simp [ham, dotProduct, Fin.sum_univ_four]; ring

private theorem bar_norm (q : Fin 4 → ℝ) : bar q ⬝ᵥ bar q = q ⬝ᵥ q := by
  simp [bar, dotProduct, Fin.sum_univ_four]

private theorem ham_bar_zero (x q : Fin 4 → ℝ) : ham (bar x) q 0 = q ⬝ᵥ x := by
  simp [ham, bar, dotProduct, Fin.sum_univ_four]; ring

/-- Every rotation is the action of a unit quaternion. -/
private theorem exists_turn {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (hd : R.det = 1) :
    ∃ q : Fin 4 → ℝ, q ⬝ᵥ q = 1 ∧ turn q = R := by
  obtain ⟨α, β, γ, rfl⟩ := OmegaMath.SU2EulerCover.so3_euler R hR hd
  let z (θ : ℝ) : Fin 4 → ℝ := ![Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)]
  let y (θ : ℝ) : Fin 4 → ℝ := ![Real.cos (θ / 2), 0, Real.sin (θ / 2), 0]
  have hc (θ : ℝ) : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ θ two_ne_zero]
  have hs (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  have hz (θ : ℝ) : turn (z θ) = OmegaMath.SU2EulerCover.rotZ3 θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, z, OmegaMath.SU2EulerCover.rotZ3, hc θ, hs θ] <;> ring
  have hy (θ : ℝ) : turn (y θ) = OmegaMath.SU2EulerCover.rotY3 θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, y, OmegaMath.SU2EulerCover.rotY3, hc θ, hs θ] <;> ring
  have nz (θ : ℝ) : z θ ⬝ᵥ z θ = 1 := by
    simp [z, dotProduct, Fin.sum_univ_four, ← pow_two]
  have ny (θ : ℝ) : y θ ⬝ᵥ y θ = 1 := by
    simp [y, dotProduct, Fin.sum_univ_four, ← pow_two]
  exact ⟨ham (ham (z α) (y β)) (z γ), by simp [ham_norm, nz, ny],
    by rw [turn_ham, turn_ham, hz, hy, hz]⟩

/-- Six traceless symmetric matrices. With the weights `probeWeight` their tensor squares add up to
six times the projection onto the traceless symmetric matrices. -/
private def probe : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0], !![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

private def probeWeight : Fin 6 → ℝ := ![3, 3, 3, 2, 2, 2]

private theorem probe_symm (k : Fin 6) : (probe k).IsSymm := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [probe]

private theorem probe_trace (k : Fin 6) : (probe k).trace = 0 := by
  fin_cases k <;> simp [probe, trace, Fin.sum_univ_three]

/-- The trace of a rotation on the traceless symmetric matrices, homogenised in the quaternion. -/
private theorem quadrupole_trace (p : Fin 4 → ℝ) :
    ∑ k, probeWeight k * (turn p * probe k * (turn p)ᵀ * probe k).trace =
      6 * (16 * p 0 ^ 4 - 12 * p 0 ^ 2 * (p ⬝ᵥ p) + (p ⬝ᵥ p) ^ 2) := by
  have expand (M : Matrix (Fin 3) (Fin 3) ℝ) :
      ∑ k, probeWeight k * (M * probe k * Mᵀ * probe k).trace =
        6 * (M 0 0 * M 1 1 + M 0 1 * M 1 0 + M 0 0 * M 2 2 + M 0 2 * M 2 0
          + M 1 1 * M 2 2 + M 1 2 * M 2 1)
        + 4 * (M 0 0 ^ 2 + M 1 1 ^ 2 + M 2 2 ^ 2)
        - 2 * (M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 + M 1 2 ^ 2 + M 2 0 ^ 2 + M 2 1 ^ 2) := by
    simp [Fin.sum_univ_six, probe, probeWeight, trace, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [expand]
  simp [turn, dotProduct, Fin.sum_univ_four]
  ring

/-- Erasing every quadrupole gives the quartic moment identity for the quaternions. -/
private theorem quartic_of_erased {N : ℕ} {w : Fin N → ℝ} {q : Fin N → Fin 4 → ℝ}
    (hq : ∀ i, q i ⬝ᵥ q i = 1)
    (h : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
      ∑ i, w i • (turn (q i) * Q * (turn (q i))ᵀ) = 0) (x : Fin 4 → ℝ) :
    ∑ i, w i * (16 * (q i ⬝ᵥ x) ^ 4 - 12 * (q i ⬝ᵥ x) ^ 2 * (x ⬝ᵥ x) + (x ⬝ᵥ x) ^ 2) = 0 := by
  have per (i) : 6 * (16 * (q i ⬝ᵥ x) ^ 4 - 12 * (q i ⬝ᵥ x) ^ 2 * (x ⬝ᵥ x) + (x ⬝ᵥ x) ^ 2) =
      ∑ k, probeWeight k * ((turn x)ᵀ * (turn (q i) * probe k * (turn (q i))ᵀ) *
        turn x * probe k).trace := by
    have := quadrupole_trace (ham (bar x) (q i))
    rw [ham_bar_zero, ham_norm, bar_norm, hq, mul_one, turn_ham, turn_bar] at this
    rw [← this]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have zero (k) : ∑ i, w i * ((turn x)ᵀ * (turn (q i) * probe k * (turn (q i))ᵀ) *
        turn x * probe k).trace = 0 := by
    have := congrArg (fun M => ((turn x)ᵀ * M * turn x * probe k).trace)
      (h _ (probe_symm k) (probe_trace k))
    simpa [Matrix.mul_sum, Matrix.sum_mul, trace_sum] using this
  have six : 6 * ∑ i, w i * (16 * (q i ⬝ᵥ x) ^ 4 - 12 * (q i ⬝ᵥ x) ^ 2 * (x ⬝ᵥ x) +
      (x ⬝ᵥ x) ^ 2) = 0 := by
    calc
      _ = ∑ i, ∑ k, probeWeight k * (w i * ((turn x)ᵀ * (turn (q i) * probe k *
          (turn (q i))ᵀ) * turn x * probe k).trace) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, per, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, zero, mul_zero, Finset.sum_const_zero]
  linarith

private theorem nine_le {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (R : Fin N → orthogonalGroup (Fin 3) ℝ)
    (h : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
      ∑ i, w i • ((R i).1 * Q * (R i).1ᵀ) = 0) : 9 ≤ N := by
  have lift (i) : ∃ q : Fin 4 → ℝ, q ⬝ᵥ q = 1 ∧ ∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
      turn q * Q * (turn q)ᵀ = (R i).1 * Q * (R i).1ᵀ := by
    have ho : (R i).1ᵀ * (R i).1 = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (R i).2
    have hd : (R i).1.det * (R i).1.det = 1 := by
      have := congrArg det ho
      rwa [det_mul, det_transpose, det_one] at this
    obtain ⟨q, hq, ht⟩ := exists_turn (R := (R i).1.det • (R i).1)
      (by rw [transpose_smul, smul_mul_smul_comm, hd, ho, one_smul])
      (by rw [det_smul, Fintype.card_fin]; linear_combination (1 + (R i).1.det ^ 2) * hd)
    refine ⟨q, hq, fun Q => ?_⟩
    rw [ht, transpose_smul, smul_mul_assoc, smul_mul_smul_comm, hd, one_smul]
  choose q hq ht using lift
  have hz := quartic_of_erased (w := w) hq (by simpa only [ht] using h)
  have := quartic_moment_card w hw q
    ⟨⟨0, hN⟩, fun h0 => by simpa [h0] using hq ⟨0, hN⟩⟩
    (∑ i, w i • ((3 / 4 : ℝ) • vecMulVec (q i) (q i) - (1 / 16 : ℝ) • 1)) fun x => by
      have hB : x ⬝ᵥ (∑ i, w i • ((3 / 4 : ℝ) • vecMulVec (q i) (q i) - (1 / 16 : ℝ) • 1)) *ᵥ x =
          ∑ i, w i * (3 / 4 * (q i ⬝ᵥ x) ^ 2 - 1 / 16 * (x ⬝ᵥ x)) := by
        rw [sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [-mul_eq_mul_left_iff, smul_mulVec, sub_mulVec, vecMulVec_mulVec, dotProduct_sub,
          dotProduct_smul, dotProduct_comm x (q i)]
        ring
      have h16 : 16 * (∑ i, w i * (q i ⬝ᵥ x) ^ 4 -
          (x ⬝ᵥ x) * ∑ i, w i * (3 / 4 * (q i ⬝ᵥ x) ^ 2 - 1 / 16 * (x ⬝ᵥ x))) = 0 := by
        rw [← hz x, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hB]
      linarith
  omega

/-- The three rotations by multiples of a third turn about the third coordinate axis. -/
private noncomputable def axial : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![1, !![-1 / 2, -(√3 / 2), 0; √3 / 2, -1 / 2, 0; 0, 0, 1],
    !![-1 / 2, √3 / 2, 0; -(√3 / 2), -1 / 2, 0; 0, 0, 1]]

/-- The three cyclic coordinate permutations, rotations about a body diagonal. -/
private def cyclic : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![1, !![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0]]

private theorem axial_mem (j : Fin 3) : axial j ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
  · ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [axial, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  · fin_cases j <;> simp [axial, det_fin_three] <;> linarith

private theorem cyclic_mem (j : Fin 3) : cyclic j ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
  · ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [cyclic, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j <;> simp [cyclic, det_fin_three]

/-- Averaging over the body diagonal leaves one coordinate, which the axial average removes. -/
private theorem nine_erase {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (ht : Q.trace = 0) :
    ∑ j, ∑ k, axial j * cyclic k * Q * (axial j * cyclic k)ᵀ = 0 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have inner : ∑ k, cyclic k * Q * (cyclic k)ᵀ =
      (Q 0 1 + Q 1 2 + Q 0 2) • !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
    have s1 := hQ.apply 0 1
    have s2 := hQ.apply 0 2
    have s3 := hQ.apply 1 2
    rw [trace_fin_three] at ht
    ext a b
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply, transpose_apply]
       simp [cyclic]) <;> linarith
  have outer : ∑ j, axial j * !![0, 1, 1; 1, 0, 1; 1, 1, 0] * (axial j)ᵀ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply, transpose_apply]
       simp [axial]) <;> linarith
  calc
    _ = ∑ j, axial j * (∑ k, cyclic k * Q * (cyclic k)ᵀ) * (axial j)ᵀ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    _ = 0 := by
      simp only [inner, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, outer, smul_zero]

/-- Orthogonal transformations of `ℝ³` with positive weights that average every traceless symmetric
matrix to zero number at least nine, and nine rotations with equal weights suffice. -/
theorem nine_least_quadrupole_erasure :
    (∀ N : ℕ, 0 < N → ∀ w : Fin N → ℝ, (∀ i, 0 < w i) →
      ∀ R : Fin N → orthogonalGroup (Fin 3) ℝ,
        (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
          ∑ i, w i • ((R i).1 * Q * (R i).1ᵀ) = 0) → 9 ≤ N) ∧
    ∃ R : Fin 9 → specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm → Q.trace = 0 →
        ∑ i, (R i).1 * Q * (R i).1ᵀ = 0 := by
  refine ⟨fun N hN w hw R h => nine_le hN w hw R h, ?_⟩
  let g : Fin 3 × Fin 3 → specialOrthogonalGroup (Fin 3) ℝ :=
    fun a => ⟨axial a.1, axial_mem a.1⟩ * ⟨cyclic a.2, cyclic_mem a.2⟩
  refine ⟨fun i => g ((finProdFinEquiv (m := 3) (n := 3)).symm i), fun Q hQ ht => ?_⟩
  rw [Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 3)).symm
    (fun a => (g a).1 * Q * (g a).1ᵀ), Fintype.sum_prod_type]
  exact nine_erase hQ ht

end D5.S3.Geometry.SphericalDesigns.QuarticMomentRotationCount
