/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact spectrum and leading-eigenvalue defect bounds for a fixed real five-by-five Gram perturbation. -/

import D5.S3.SpectralTopology.RealSymmetricEigenvaluePerturbation
import Mathlib.Tactic

/-!
Omega original.

# Spectrum of a fixed five-by-five Gram perturbation

The rational reference and direction are kept in their existing namespace.
The leading eigenvalue is certified by an invariant plane and an entrywise comparison.
-/

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix.Norms.Frobenius

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefectSpectrum

/-- The top root of the compressed perturbation yields the sharp first-order defect. -/
private theorem top_defect_bounds (t lam : ℝ) (ht' : t < 1 / 2)
    (hRayleigh : 5 - (44 / 125 : ℝ) * t ≤ lam)
    (hRoot : (lam - (5 - (44 / 125 : ℝ) * t)) * (lam - (14 / 125 : ℝ) * t) =
        ((3 / 125 : ℝ) * t) ^ 2) :
    (44 / 125 : ℝ) * t - (9 / 62500 : ℝ) * t ^ 2 ≤ 5 - lam ∧
      5 - lam ≤ (44 / 125 : ℝ) * t := by
  have hGap : 4 ≤ lam - (14 / 125 : ℝ) * t := by linarith only [ht', hRayleigh]
  have hErr : 0 ≤ lam - (5 - (44 / 125 : ℝ) * t) := sub_nonneg.mpr hRayleigh
  have hMul := mul_le_mul_of_nonneg_left hGap hErr
  rw [hRoot] at hMul
  constructor <;> nlinarith only [hMul, hRayleigh]

/-- Upper eigenvalue formula for the R97 plane with diagonal
`5 - (44/125)t, (14/125)t` and off-diagonal `(3/125)t`. -/
private noncomputable def planeTop (t : ℝ) : ℝ :=
  ((5 - (44 / 125 : ℝ) * t) + (14 / 125 : ℝ) * t +
    Real.sqrt (((5 - (44 / 125 : ℝ) * t) - (14 / 125 : ℝ) * t) ^ 2 +
      4 * ((3 / 125 : ℝ) * t) ^ 2)) / 2

private theorem planeTop_ge_diagonal (t : ℝ) : 5 - (44 / 125 : ℝ) * t ≤ planeTop t := by
  unfold planeTop
  have hdiscr : ((5 - (44 / 125 : ℝ) * t) - (14 / 125 : ℝ) * t) ≤
      Real.sqrt (((5 - (44 / 125 : ℝ) * t) - (14 / 125 : ℝ) * t) ^ 2 +
        4 * ((3 / 125 : ℝ) * t) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  linarith only [hdiscr]

private theorem planeTop_characteristic (t : ℝ) :
    (planeTop t - (5 - (44 / 125 : ℝ) * t)) *
      (planeTop t - (14 / 125 : ℝ) * t) = ((3 / 125 : ℝ) * t) ^ 2 := by
  unfold planeTop
  have hs := Real.sq_sqrt (show 0 ≤
    ((5 - (44 / 125 : ℝ) * t) - (14 / 125 : ℝ) * t) ^ 2 +
      4 * ((3 / 125 : ℝ) * t) ^ 2 by positivity)
  nlinarith only [hs]

private theorem planeTop_defect_bounds {t : ℝ} (ht : t < 1 / 4) :
    (44 / 125 : ℝ) * t - (9 / 62500 : ℝ) * t ^ 2 ≤ 5 - planeTop t ∧
      5 - planeTop t ≤ (44 / 125 : ℝ) * t :=
  top_defect_bounds t (planeTop t) (by linarith)
    (planeTop_ge_diagonal t) (planeTop_characteristic t)

/-- A quantitative sharpness comparison for the scalar family as `t` tends to zero. -/
private theorem planeTop_defect_ratio {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 4) :
    let defect := 5 - planeTop t
    0 < defect ∧
      (125 / 44 : ℝ) < ((44 / 125 : ℝ) * t ^ 2) / defect ^ 2 ∧
      ((44 / 125 : ℝ) * t ^ 2) / defect ^ 2 ≤ 125 / 44 + t / 100 := by
  dsimp only
  let defect := 5 - planeTop t
  change 0 < defect ∧
    (125 / 44 : ℝ) < ((44 / 125 : ℝ) * t ^ 2) / defect ^ 2 ∧
    ((44 / 125 : ℝ) * t ^ 2) / defect ^ 2 ≤ 125 / 44 + t / 100
  have hstrict : 5 - (44 / 125 : ℝ) * t < planeTop t := by
    refine (planeTop_ge_diagonal t).lt_of_ne ?_
    intro heq
    have hchar := planeTop_characteristic t
    rw [← heq, sub_self, zero_mul] at hchar
    have hcross : 0 < ((3 / 125 : ℝ) * t) ^ 2 := by positivity
    exact hcross.ne' hchar.symm
  let d := defect / t
  have hd_low : (44 / 125 : ℝ) - (9 / 62500 : ℝ) * t ≤ d := by
    apply (le_div_iff₀ ht).2
    nlinarith only [(planeTop_defect_bounds ht').1]
  have hd_high : d < (44 / 125 : ℝ) := by
    apply (div_lt_iff₀ ht).2
    linarith only [hstrict]
  have hd_third : (1 / 3 : ℝ) ≤ d := by linarith only [hd_low, ht']
  have hd_pos : 0 < d := by linarith only [hd_third]
  have hdef_pos : 0 < defect := (div_pos_iff_of_pos_right ht).1 hd_pos
  have hratio : ((44 / 125 : ℝ) * t ^ 2) / defect ^ 2 = (44 / 125 : ℝ) / d ^ 2 := by
    dsimp [d]
    field_simp
  have hd_sq : 0 < d ^ 2 := by positivity
  have hd_sq_lb : (1 / 3 : ℝ) ^ 2 ≤ d ^ 2 := by
    exact pow_le_pow_left₀ (by norm_num) hd_third 2
  rw [hratio]
  refine ⟨hdef_pos, (lt_div_iff₀ hd_sq).2 ?_, ?_⟩
  · have hsq := pow_lt_pow_left₀ hd_high hd_pos.le (by decide : 2 ≠ 0)
    nlinarith only [hsq]
  have hnum : (44 / 125 : ℝ) ^ 2 - d ^ 2 ≤ (9 / 62500 : ℝ) * t := by
    calc
      _ = ((44 / 125 : ℝ) - d) * ((44 / 125 : ℝ) + d) := by ring
      _ ≤ ((9 / 62500 : ℝ) * t) * 1 :=
        mul_le_mul (by linarith only [hd_low]) (by linarith only [hd_high])
          (by linarith only [hd_pos]) (by positivity)
      _ = _ := mul_one _
  have hden : (1 / 27 : ℝ) ≤ (44 / 125 : ℝ) * d ^ 2 := by
    linarith only [hd_sq_lb]
  have herror := mul_le_mul_of_nonneg_left hden (show 0 ≤ t / 100 by positivity)
  apply (div_le_iff₀ hd_sq).2
  nlinarith only [hnum, herror, ht]

open Matrix
open scoped Matrix.Norms.Frobenius
open D5.S3.SpectralTopology.RealSymmetricEigenvaluePerturbation
  (abs_eigenvalues₀_sub_le_of_real_entry_le)

/-- Exact action on an independent pair certifies the upper plane root as an
eigenvalue of the ambient real matrix. -/
private theorem planeTop_mem_eigenvalues₀_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.IsHermitian) {t : ℝ} (ht : 0 < t) (u v : ι → ℝ)
    (hind : LinearIndependent ℝ ![u, v])
    (hu : R *ᵥ u = (5 - (44 / 125 : ℝ) * t) • u + ((3 / 125 : ℝ) * t) • v)
    (hv : R *ᵥ v = ((3 / 125 : ℝ) * t) • u + ((14 / 125 : ℝ) * t) • v) :
    ∃ k, hR.eigenvalues₀ k = planeTop t := by
  let a := 5 - (44 / 125 : ℝ) * t
  let b := (3 / 125 : ℝ) * t
  let d := (14 / 125 : ℝ) * t
  let lam := planeTop t
  let w := b • u + (lam - a) • v
  have hb : 0 < b := by dsimp [b]; positivity
  have hw : w ≠ 0 := fun hz => hb.ne' ((LinearIndependent.pair_iff.mp hind b (lam - a) hz).1)
  have hchar : (lam - a) * (lam - d) = b ^ 2 := planeTop_characteristic t
  have hcoef : b * b + (lam - a) * d = lam * (lam - a) := by nlinarith only [hchar]
  have heig : R *ᵥ w = lam • w := by
    dsimp only [w]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hu, hv]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change b * (a * u i + b * v i) + (lam - a) * (b * u i + d * v i) =
      lam * (b * u i + (lam - a) * v i)
    calc
      _ = lam * (b * u i) + (b * b + (lam - a) * d) * v i := by ring
      _ = _ := by rw [hcoef]; ring
  have hspectrum : lam ∈ spectrum ℝ R := by
    rw [← Matrix.spectrum_toLpLin 2]
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 w)
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [Matrix.toLpLin_apply, heig]
      rfl
    · exact fun hz => hw (by simpa using congrArg (WithLp.ofLp (p := 2)) hz)
  obtain ⟨k, hk⟩ := hR.spectrum_real_eq_range_eigenvalues ▸ hspectrum
  exact ⟨_, hk⟩

private abbrev Joint := Fin 5 × Fin 5

/-- Under the exact entrywise perturbation bound and plane eigenvalue membership, the R97
square-root branch is the largest real eigenvalue. -/
private theorem top_eigenvalue_eq_planeTop_of_entry_le {S R : Matrix Joint Joint ℝ}
    (hS : S.IsHermitian) (hR : R.IsHermitian) {t : ℝ} (ht : t < 1 / 4)
    (hsecond : hS.eigenvalues₀ 1 = 4)
    (hentry : ∀ i j, |R i j - S i j| ≤ t / 10)
    (hPlane : ∃ k, hR.eigenvalues₀ k = planeTop t) :
    hR.eigenvalues₀ 0 = planeTop t := by
  have hw := abs_eigenvalues₀_sub_le_of_real_entry_le
    (finProdFinEquiv : Joint ≃ Fin 25) hS hR hentry 1
  rw [hsecond] at hw
  have hupper : hR.eigenvalues₀ 1 ≤ 4 + 5 * t / 2 := by
    have := (le_abs_self (hR.eigenvalues₀ 1 - 4)).trans hw
    norm_num at this
    linarith only [this]
  have hsep : 4 + 5 * t / 2 < planeTop t :=
    (show 4 + 5 * t / 2 < 5 - (44 / 125 : ℝ) * t by linarith only [ht]).trans_le
      (planeTop_ge_diagonal t)
  obtain ⟨k, hk⟩ := hPlane
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : Fin (Fintype.card Joint)) ≤ k := by
      change 1 ≤ k.val
      exact Nat.one_le_iff_ne_zero.mpr (fun h => hne (Fin.ext h))
    have hle := (hR.eigenvalues₀_antitone h1).trans hupper
    exact (not_le_of_gt hsep) (hk ▸ hle)
  simpa only [hk0] using hk

/-- The pointwise ratio along the matrix perturbation has a sharp scalar limit
under the reference second eigenvalue, entrywise bound and exact plane action. -/
private theorem perturbation_defect_ratio {S W : Matrix Joint Joint ℝ} {t : ℝ}
    (ht : 0 < t) (ht' : t < 1 / 4) (hS : S.IsHermitian)
    (hR : (S - t • W).IsHermitian) (hsecond : hS.eigenvalues₀ 1 = 4)
    (hentry : ∀ i j, |W i j| ≤ 1 / 10) (hNorm : ‖W‖ ^ 2 = (44 / 125 : ℝ))
    (u v : Joint → ℝ) (hind : LinearIndependent ℝ ![u, v])
    (hu : (S - t • W) *ᵥ u = (5 - (44 / 125 : ℝ) * t) • u + ((3 / 125 : ℝ) * t) • v)
    (hv : (S - t • W) *ᵥ v = ((3 / 125 : ℝ) * t) • u + ((14 / 125 : ℝ) * t) • v) :
    let defect := 5 - hR.eigenvalues₀ 0
    0 < defect ∧
      (125 / 44 : ℝ) < ‖S - (S - t • W)‖ ^ 2 / defect ^ 2 ∧
      ‖S - (S - t • W)‖ ^ 2 / defect ^ 2 ≤ 125 / 44 + t / 100 := by
  have hbound (i j : Joint) : |(S - t • W) i j - S i j| ≤ t / 10 := by
    change |S i j - t * W i j - S i j| ≤ t / 10
    rw [show S i j - t * W i j - S i j = -(t * W i j) by ring,
      abs_neg, abs_mul, abs_of_pos ht]
    calc
      _ ≤ t * (1 / 10) := mul_le_mul_of_nonneg_left (hentry i j) ht.le
      _ = _ := by ring
  have hlambda := top_eigenvalue_eq_planeTop_of_entry_le hS hR ht' hsecond hbound
    (planeTop_mem_eigenvalues₀_of_mulVec hR ht u v hind hu hv)
  have hdist : ‖S - (S - t • W)‖ ^ 2 = (44 / 125 : ℝ) * t ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, hNorm, mul_comm]
  dsimp only
  rw [hlambda, hdist]
  exact planeTop_defect_ratio ht ht'

end D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefectSpectrum

end

section

open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace R99ConcreteWeyl

abbrev Joint := Fin 5 × Fin 5

def omegaQ (p : Joint) : ℚ := if p.1 = p.2 then 1 else 0

def omegaFourQ (p : Joint) : ℚ :=
  if p.1 = p.2 ∧ p.1 < 4 then 1 else 0

private def zQ (p : Joint) : ℚ := omegaFourQ p / 2 - (if p = (4, 4) then 2 else 0)

def A (p q : Joint) : ℚ :=
  omegaFourQ p * omegaFourQ q -
    (if p = q.swap ∧ p.1 < 4 ∧ p.2 < 4 then 1 else 0)

def C (p q : Joint) : ℚ := omegaQ p * omegaQ q - (if p = q.swap then 1 else 0) - A p q

def D (p q : Joint) : ℚ :=
  let i := p.1
  let j := p.2
  let k := q.1
  let l := q.2
  if i < 4 ∧ j < 4 ∧ k < 4 ∧ l < 4 ∧
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
    (-1) ^ ([decide (i > j), decide (i > k), decide (i > l),
      decide (j > k), decide (j > l), decide (k > l)].count true)
  else 0

def SQ : Matrix Joint Joint ℚ := 1 + Matrix.of A + Matrix.of C + Matrix.of D

def WQ : Matrix Joint Joint ℚ :=
  Matrix.of fun p q => (2 / 25) * A p q + C p q / 10 + D p q / 25

private def signedTable : Fin 5 → Fin 5 → ℤ :=
  ![![1, 2, 3, 4, 5], ![2, -1, 4, -3, 6], ![3, -4, -1, 2, 7],
    ![4, 3, -2, -1, 8], ![5, -6, -7, -8, -1]]

def factorQ : Matrix (Fin 8) Joint ℚ := Matrix.of fun k p =>
  let label : ℤ := (k.val : ℤ) + 1
  let value := signedTable p.1 p.2
  (if p.2 = 0 then 1 else -1) * (if value = label then 1 else if value = -label then -1 else 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
-- The Gram identity supplies symmetry in reference_hermitian and factorization in
-- reference_gram and AnchoredFiveByFiveDefect.reference_psd and reference_factorQ.
theorem reference_entries (p q : Joint) : SQ p q = (factorQᵀ * factorQ) p q := by
  have h : ∀ r : Joint × Joint, SQ r.1 r.2 = (factorQᵀ * factorQ) r.1 r.2 := by
    decide +kernel
  exact h (p, q)

-- The rational symmetry is cast in perturbation_hermitian for the spectral comparison.
private theorem direction_symmetricQ (p q : Joint) : WQ p q = WQ q p := by
  have h : ∀ r : Joint × Joint, WQ r.1 r.2 = WQ r.2 r.1 := by decide +kernel
  exact h (p, q)

-- The rational bound supplies the entrywise Weyl premise via entry_bound.
private theorem entry_boundQ : ∀ p q, |WQ p q| ≤ 1 / 10 := by decide +kernel

-- The rational sum supplies the squared Frobenius norm via square_norm.
private theorem square_sumQ : ∑ p, ∑ q, WQ p q ^ 2 = 44 / 125 := by decide +kernel

-- The rational reference action is cast in perturbation_plane. Its first component
-- also supplies top_factor_mul_referenceQ in AnchoredFiveByFiveDefect.
theorem reference_planeQ :
    (∀ p, (SQ *ᵥ omegaQ) p = 5 * omegaQ p) ∧
    (∀ p, (SQ *ᵥ zQ) p = 0) := by decide +kernel

-- The rational direction action is cast in perturbation_plane for the ratio proof.
private theorem direction_planeQ :
    (∀ p, (WQ *ᵥ omegaQ) p = (44 / 125) * omegaQ p - (3 / 125) * zQ p) ∧
    (∀ p, (WQ *ᵥ zQ) p = -(3 / 125) * omegaQ p - (14 / 125) * zQ p) := by decide +kernel

def S : Matrix Joint Joint ℝ := SQ.map Rat.cast
def W : Matrix Joint Joint ℝ := WQ.map Rat.cast
private def omega (p : Joint) : ℝ := omegaQ p
private def z (p : Joint) : ℝ := zQ p

private theorem cast_mulVec {m n : Type*} [Fintype n]
    (M : Matrix m n ℚ) (v : n → ℚ) (i : m) :
    ((M *ᵥ v) i : ℝ) = (M.map Rat.cast *ᵥ fun j => (v j : ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Rat.cast_sum]

theorem reference_hermitian : S.IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.map_apply]
  rw [reference_entries p q, reference_entries q p]
  congr 1
  simp only [Matrix.mul_apply, transpose_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem perturbation_hermitian (t : ℝ) : (S - t • W).IsHermitian := by
  have hW : W.IsHermitian := by
    ext p q
    simpa [W] using congrArg (Rat.cast : ℚ → ℝ) (direction_symmetricQ q p)
  exact reference_hermitian.sub (hW.smul (by simp : star t = t))

private theorem entry_bound (p q : Joint) : |W p q| ≤ 1 / 10 := by
  change |(WQ p q : ℝ)| ≤ 1 / 10
  have hc := (Rat.cast_le (K := ℝ)).2 (entry_boundQ p q)
  simpa using hc

private theorem square_norm : ‖W‖ ^ 2 = (44 / 125 : ℝ) := by
  have h : (∑ p, ∑ q, ‖W p q‖ ^ (2 : ℝ)) = (44 / 125 : ℝ) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) square_sumQ
    push_cast [Rat.cast_sum] at hcast
    simpa only [W, Matrix.map_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hcast
  rw [Matrix.frobenius_norm_def, h, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by norm_num)

private theorem independent_plane : LinearIndependent ℝ ![omega, z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h₀ := congrFun hc ((0, 0) : Joint)
  have h₄ := congrFun hc ((4, 4) : Joint)
  change c 0 * omega (0, 0) + c 1 * z (0, 0) = 0 at h₀
  change c 0 * omega (4, 4) + c 1 * z (4, 4) = 0 at h₄
  norm_num [omega, omegaQ, z, zQ, omegaFourQ] at h₀ h₄
  have hc₀ : c 0 = 0 := by linarith
  have hc₁ : c 1 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

private theorem perturbation_plane (t : ℝ) :
    (S - t • W) *ᵥ omega =
      (5 - (44 / 125 : ℝ) * t) • omega + ((3 / 125 : ℝ) * t) • z ∧
    (S - t • W) *ᵥ z =
      ((3 / 125 : ℝ) * t) • omega + ((14 / 125 : ℝ) * t) • z := by
  have hsOmega (p : Joint) : (S *ᵥ omega) p = 5 * omega p := by
    simpa [S, omega, cast_mulVec, show omega = (fun j => (omegaQ j : ℝ)) from rfl] using congrArg (Rat.cast : ℚ → ℝ) (reference_planeQ.1 p)
  have hsZ (p : Joint) : (S *ᵥ z) p = 0 := by
    simpa [S, z, cast_mulVec, show z = (fun j => (zQ j : ℝ)) from rfl] using congrArg (Rat.cast : ℚ → ℝ) (reference_planeQ.2 p)
  have hwOmega (p : Joint) :
      (W *ᵥ omega) p = (44 / 125) * omega p - (3 / 125) * z p := by
    simpa [W, omega, z, cast_mulVec, show omega = (fun j => (omegaQ j : ℝ)) from rfl,
      show z = (fun j => (zQ j : ℝ)) from rfl] using congrArg (Rat.cast : ℚ → ℝ) (direction_planeQ.1 p)
  have hwZ (p : Joint) : (W *ᵥ z) p = -(3 / 125) * omega p - (14 / 125) * z p := by
    simpa [W, omega, z, cast_mulVec, show omega = (fun j => (omegaQ j : ℝ)) from rfl,
      show z = (fun j => (zQ j : ℝ)) from rfl] using congrArg (Rat.cast : ℚ → ℝ) (direction_planeQ.2 p)
  constructor <;> funext p <;>
    simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, hsOmega, hsZ, hwOmega, hwZ] <;> ring

end R99ConcreteWeyl

end

section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace R99ConcreteWeyl

private theorem concrete_perturbation_ratio {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 4)
    (hsecond : reference_hermitian.eigenvalues₀ 1 = 4) :
    let h := 5 - (perturbation_hermitian t).eigenvalues₀ 0
    0 < h ∧ (125 / 44 : ℝ) < ‖S - (S - t • W)‖ ^ 2 / h ^ 2 ∧
      ‖S - (S - t • W)‖ ^ 2 / h ^ 2 ≤ 125 / 44 + t / 100 := by
  exact D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefectSpectrum.perturbation_defect_ratio
    ht ht' reference_hermitian (perturbation_hermitian t) hsecond entry_bound square_norm
    omega z independent_plane (perturbation_plane t).1 (perturbation_plane t).2

end R99ConcreteWeyl

end

section

open Matrix Polynomial
open scoped Matrix.Norms.Frobenius

namespace R99ConcreteWeyl

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def weightsQ : Fin 8 → ℚ := ![5, 4, 4, 4, 2, 2, 2, 2]
private def weights : Fin 8 → ℝ := ![5, 4, 4, 4, 2, 2, 2, 2]
private def factorR : Matrix (Fin 8) Joint ℝ := factorQ.map Rat.cast

-- The rational covariance is cast in factor_covariance to compute reference_charpoly.
private theorem factor_covarianceQ :
    factorQ * factorQᵀ = diagonal weightsQ := by
  have h : ∀ r : Fin 8 × Fin 8, (factorQ * factorQᵀ) r.1 r.2 = diagonal weightsQ r.1 r.2 := by
    decide +kernel
  ext i j
  exact h (i, j)

private theorem reference_gram : S = factorRᵀ * factorR := by
  ext p q
  change (SQ p q : ℝ) = _
  rw [reference_entries]
  simp [factorR, Matrix.mul_apply, Rat.cast_sum]

private theorem factor_covariance : factorR * factorRᵀ = diagonal weights := by
  have hw (i : Fin 8) : (weightsQ i : ℝ) = weights i := by
    fin_cases i <;> norm_num [weightsQ, weights]
  ext i j
  have hc := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun factor_covarianceQ i) j)
  simpa [factorR, Matrix.mul_apply, Rat.cast_sum, Matrix.diagonal_apply, apply_ite, hw] using hc

private theorem reference_charpoly :
    S.charpoly = X ^ 17 * (X - Polynomial.C 5) * (X - Polynomial.C 4) ^ 3 * (X - Polynomial.C 2) ^ 4 := by
  rw [reference_gram, Matrix.charpoly_mul_comm_of_le _ _ (by decide),
    factor_covariance, Matrix.charpoly_diagonal]
  norm_num [Fintype.card_prod, Fin.prod_univ_succ, weights]
  ring

private def referenceProfile : List ℝ :=
  [5, 4, 4, 4, 2, 2, 2, 2] ++ List.replicate 17 0

-- The spectral profile supplies reference_second for the Weyl comparison and
-- orbit_properties in AnchoredFiveByFiveDefect for the orbit gap.
theorem reference_spectrum :
    List.ofFn reference_hermitian.eigenvalues₀ =
      [5, 4, 4, 4, 2, 2, 2, 2] ++ List.replicate 17 0 := by
  change List.ofFn reference_hermitian.eigenvalues₀ = referenceProfile
  have hp : ((referenceProfile : Multiset ℝ).map (fun a => X - Polynomial.C a)).prod = S.charpoly := by
    rw [reference_charpoly]
    simp [referenceProfile]
    ring
  have hr : S.charpoly.roots = (referenceProfile : Multiset ℝ) := by
    rw [← hp, Polynomial.roots_multiset_prod_X_sub_C]
  have hs : referenceProfile.Pairwise (· ≥ ·) := by
    norm_num [referenceProfile, List.pairwise_cons, List.mem_replicate, List.pairwise_replicate]
  rw [← reference_hermitian.sort_roots_charpoly_eq_eigenvalues₀, hr]
  change ((referenceProfile : Multiset ℝ).map id).sort (· ≥ ·) = referenceProfile
  rw [Multiset.map_id, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq] using hs

private theorem reference_second : reference_hermitian.eigenvalues₀ 1 = (4 : ℝ) := by
  have h := congrArg (fun l : List ℝ => l[1]?) reference_spectrum
  rw [List.getElem?_ofFn] at h
  change some (reference_hermitian.eigenvalues₀ 1) = some 4 at h
  exact Option.some.inj h

theorem concrete_perturbation_ratio_of_pos_lt_quarter {t : ℝ}
    (ht : 0 < t) (ht' : t < 1 / 4) :
    let h := 5 - (perturbation_hermitian t).eigenvalues₀ 0
    0 < h ∧ (125 / 44 : ℝ) < ‖S - (S - t • W)‖ ^ 2 / h ^ 2 ∧
      ‖S - (S - t • W)‖ ^ 2 / h ^ 2 ≤ 125 / 44 + t / 100 :=
  concrete_perturbation_ratio ht ht' reference_second

end R99ConcreteWeyl

end
