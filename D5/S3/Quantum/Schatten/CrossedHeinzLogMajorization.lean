/- GID: D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/CrossedHeinzLogMajorization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full parameter classification for crossed-Heinz weak log-majorization. -/

import D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
import D5.S3.Quantum.Schatten.ProductLogMajorization
import D5.S3.Quantum.Schatten.DiagonalSingularValues
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.Isometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-! Classification of the crossed-Heinz weak log-majorization parameters. -/

noncomputable section

open Matrix Filter Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def prefixProduct {n : ℕ} (M : Mat n) (k : ℕ) (hk : k ≤ n) : ℝ :=
  ∏ i : Fin k, singularValuesSorted M ⟨i.val, by simpa using i.isLt.trans_le hk⟩

/-- Every nonempty prefixProduct of the decreasing singular-value list is compared. -/
def UniversalWeakLog (n : ℕ) (t : ℝ) : Prop :=
  ∀ (A B : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → B.PosSemidef →
    ∀ (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ n),
      prefixProduct (crossedHeinz t A B) k hk ≤ prefixProduct (A+B) k hk

private theorem prefix_mul {n : ℕ} (A B : Mat n) {k : ℕ} (hk : k ≤ n) :
    prefixProduct (A * B) k hk ≤ prefixProduct A k hk * prefixProduct B k hk := by
  simpa only [prefixProduct, Finset.prod_mul_distrib] using
    horn_weak_log_majorization A B k (by simpa using hk)

private theorem prefix_nonneg {n : ℕ} (A : Mat n) {k : ℕ} (hk : k ≤ n) :
    0 ≤ prefixProduct A k hk :=
  Finset.prod_nonneg fun _ _ => singularValuesSorted_nonneg _ _

private theorem sv_gram {n : ℕ} (A : Mat n) (i : Fin (Fintype.card (Fin n))) :
    singularValuesSorted A i =
      Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) := by
  have same_eigenvalue {H K : Mat n} (hH : H.IsHermitian) (hK : K.IsHermitian)
      (h : H = K) : hH.eigenvalues₀ i = hK.eigenvalues₀ i := by
    subst K
    rfl
  rw [singularValuesSorted_eq_sqrt_eigenvalues_zero]
  exact congrArg Real.sqrt (same_eigenvalue
    (isHermitian_mul_conjTranspose_self Aᴴ) (isHermitian_conjTranspose_mul_self A)
    (congrArg (fun X : Mat n => Aᴴ * X) (Matrix.conjTranspose_conjTranspose A)))

private noncomputable def spectralIndex (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private theorem sv_cap {n : ℕ} (A : Mat n) (hn : 0 < n) :
    singularValuesSorted A ⟨0, by simpa using hn⟩ = ‖A‖ := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let H := Aᴴ * A
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  have htop : hH.isHermitian.eigenvalues₀ i₀ = ‖H‖ := by
    apply le_antisymm
    · have hs : hH.isHermitian.eigenvalues₀ i₀ ∈ spectrum ℝ H := by
        simpa [Matrix.IsHermitian.eigenvalues, spectralIndex] using
          hH.isHermitian.eigenvalues_mem_spectrum_real
            ((spectralIndex n) i₀)
      exact (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hs)
    · obtain ⟨j, hj⟩ := Set.mem_range.mp
        (hH.isHermitian.spectrum_real_eq_range_eigenvalues ▸
          CStarAlgebra.norm_mem_spectrum_of_nonneg H hH.nonneg)
      rw [← hj, Matrix.IsHermitian.eigenvalues]
      exact hH.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  rw [sv_gram]
  change Real.sqrt (hH.isHermitian.eigenvalues₀ i₀) = _
  rw [htop]
  change Real.sqrt ‖Aᴴ * A‖ = _
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Real.sqrt_sq (norm_nonneg A)]

private theorem prefix_all {n : ℕ} (M : Mat n) :
    prefixProduct M n le_rfl = ‖M.det‖ := by
  classical
  have hprod : (∏ i, singularValues M i) = ‖M.det‖ := by
    have hs (i : Fin n) : singularValues M i ^ 2 =
        (isHermitian_conjTranspose_mul_self M).eigenvalues i := by
      simp only [singularValues, conjTranspose_conjTranspose]
      exact Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg M i)
    have he : (∏ i, singularValues M i) ^ 2 = ‖M.det‖ ^ 2 := by
      rw [← Finset.prod_pow]
      simp_rw [hs]
      have hd := congrArg Complex.re
        (isHermitian_conjTranspose_mul_self M).det_eq_prod_eigenvalues
      simp only [det_mul, det_conjTranspose, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_prod, Complex.ofReal_re] at hd
      rw [← hd]
      simp [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact (sq_eq_sq₀ (Finset.prod_nonneg (fun i _ => singularValues_nonneg M i))
      (norm_nonneg _)).mp he
  obtain ⟨σ, hσ⟩ := exists_sorting_equiv M
  let e := finCongr (Fintype.card_fin n).symm
  calc
    prefixProduct M n le_rfl = ∏ i : Fin n, singularValuesSorted M (e i) := by
      unfold prefixProduct
      exact Finset.prod_congr rfl fun i _ =>
        congrArg (singularValuesSorted M) (Fin.ext rfl)
    _ = ∏ i : Fin (Fintype.card (Fin n)), singularValuesSorted M i :=
      e.prod_comp (singularValuesSorted M)
    _ = ∏ i : Fin (Fintype.card (Fin n)), singularValues M (σ i) :=
      Finset.prod_congr rfl fun i _ => (hσ i).symm
    _ = ∏ j : Fin n, singularValues M j := σ.prod_comp (singularValues M)
    _ = ‖M.det‖ := hprod

private theorem rpow_scale {n : ℕ} (A : Mat n) (hA : 0 ≤ A)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    CFC.rpow (c • A) r = (c^r) • CFC.rpow A r := by
  have hcm : 0 ≤ c • A := smul_nonneg hc.le hA
  simp only [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hcm, CFC.rpow_eq_cfc_real hA]
  rw [← cfc_comp_smul (R := ℝ) c (fun x : ℝ => x^r) A
    (Real.continuous_rpow_const hr.le).continuousOn hA.isSelfAdjoint,
    ← cfc_smul (c^r) (fun x : ℝ => x^r) A (Real.continuous_rpow_const hr.le).continuousOn]
  apply cfc_congr
  intro x hx
  exact Real.mul_rpow hc.le (spectrum_nonneg_of_nonneg hA hx)

private theorem cross_scale {n : ℕ} (A B : Mat n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t c : ℝ} (ht : 0 < t) (hqt : 0 < 1-t) (hc : 0 < c) :
    crossedHeinz t (c • A) (c • B) = c • crossedHeinz t A B := by
  have hpow : c^t * c^(1-t) = c := by
    rw [← Real.rpow_add hc, show t+(1-t)=1 by ring, Real.rpow_one]
  unfold crossedHeinz
  rw [rpow_scale A hA hc ht, rpow_scale B hB hc ht,
      rpow_scale B hB hc hqt, rpow_scale A hA hc hqt]
  have hpow' : c^(1-t) * c^t = c := by rw [mul_comm, hpow]
  simp [smul_mul_assoc, mul_smul_comm, smul_smul, hpow, hpow', smul_add]

private theorem pow_tangent {n : ℕ} (A : Mat n) (hA : 0 ≤ A)
    {r : ℝ} (hr : 0 < r) (hqr : 0 < 1-r) :
    CFC.rpow A r ≤ (1-r) • (1 : Mat n) + r • A := by
  have hf : Continuous (fun x : ℝ => x ^ r) := Real.continuous_rpow_const hr.le
  have he : cfc (fun x : ℝ => (1-r) + r * x) A =
      (1-r) • (1 : Mat n) + r • A := by
    rw [cfc_const_add (1-r) (fun x : ℝ => r*x) A (by fun_prop) hA.isSelfAdjoint,
      cfc_const_mul_id r A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA, ← he]
  refine cfc_mono (fun x hx => ?_) hf.continuousOn (by fun_prop)
  have h := Real.geom_mean_le_arith_mean2_weighted hr.le hqr.le
    (spectrum_nonneg_of_nonneg hA hx) zero_le_one (by ring : r + (1-r) = 1)
  simpa [Real.one_rpow, add_comm] using h

private theorem contraction {n : ℕ} {X : Mat n} (hX : X.IsHermitian)
    (hlo : -1 ≤ X) (hhi : X ≤ 1) : ‖X‖ ≤ 1 := by
  by_cases hn : 0 < n
  · letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    calc
      ‖X‖ ≤ max ‖(-1 : Mat n)‖ ‖(1 : Mat n)‖ :=
        IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi hX.isSelfAdjoint
      _ = 1 := by simp
  · have hn0 : n = 0 := by omega
    subst n
    rw [Subsingleton.elim X (0 : Mat 0), norm_zero]
    exact zero_le_one

private theorem defect_bounds {n : ℕ} (A : Mat n) (hA : 0 ≤ A)
    (hA2 : A ≤ (2 : ℝ) • (1 : Mat n)) {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) :
    let D := (1-CFC.rpow A t)*(1-CFC.rpow A (1-t))
    0 ≤ D ∧ D ≤ 1 := by
  let d := fun x : ℝ => (1-x^t)*(1-x^(1-t))
  have he : (1-CFC.rpow A t)*(1-CFC.rpow A (1-t)) = cfc d A := by
    have hconst : cfc (fun _ : ℝ => 1) A = 1 := cfc_const_one ℝ A hA.isSelfAdjoint
    have hsub (r : ℝ) (hr : 0 < r) :
        cfc (fun x : ℝ => 1 - x^r) A = 1 - CFC.rpow A r := by
      rw [cfc_sub (f := fun _ => 1) (g := fun x => x^r) (a := A)
        continuousOn_const (Real.continuous_rpow_const hr.le).continuousOn,
        hconst]
      exact congrArg (fun M : Mat n => 1-M) (CFC.rpow_eq_cfc_real hA).symm
    have htcont : Continuous (fun x : ℝ => 1 - x^t) :=
      continuous_const.sub (Real.continuous_rpow_const ht.le)
    have hqcont : Continuous (fun x : ℝ => 1 - x^(1-t)) :=
      continuous_const.sub (Real.continuous_rpow_const hq.le)
    unfold d
    rw [cfc_mul _ _ A htcont.continuousOn hqcont.continuousOn, hsub t ht, hsub (1-t) hq]
  have hscalar : ∀ x ∈ spectrum ℝ A, 0 ≤ d x ∧ d x ≤ 1 := by
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg hA hx
    have hx2 : x ≤ 2 := by
      have h' : A ≤ algebraMap ℝ (Mat n) 2 := by
        simpa [Algebra.algebraMap_eq_smul_one] using hA2
      exact (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mp h' x hx
    have ht2 : x^t ≤ 2 := by
      have hb := Real.geom_mean_le_arith_mean2_weighted ht.le hq.le hx0 zero_le_one
        (by ring : t+(1-t)=1)
      simp only [Real.one_rpow, mul_one] at hb
      nlinarith [mul_le_mul_of_nonneg_left hx2 ht.le, show t ≤ 1 by linarith]
    have hq2 : x^(1-t) ≤ 2 := by
      have hb := Real.geom_mean_le_arith_mean2_weighted hq.le ht.le hx0 zero_le_one
        (by ring : (1-t)+t=1)
      simp only [Real.one_rpow, mul_one] at hb
      nlinarith [mul_le_mul_of_nonneg_left hx2 hq.le]
    by_cases hx1 : x ≤ 1
    · have ha : x^t ≤ 1 := by simpa using Real.rpow_le_rpow hx0 hx1 ht.le
      have hb : x^(1-t) ≤ 1 := by simpa using Real.rpow_le_rpow hx0 hx1 hq.le
      refine ⟨mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), ?_⟩
      have ht1 := sub_le_self (1 : ℝ) (Real.rpow_nonneg hx0 t)
      have hq1 := sub_le_self (1 : ℝ) (Real.rpow_nonneg hx0 (1-t))
      simpa only [d, mul_one] using mul_le_mul ht1 hq1 (sub_nonneg.mpr hb) zero_le_one
    · have ha : 1 ≤ x^t := by simpa using Real.rpow_le_rpow zero_le_one (le_of_not_ge hx1) ht.le
      have hb : 1 ≤ x^(1-t) := by
        simpa using Real.rpow_le_rpow zero_le_one (le_of_not_ge hx1) hq.le
      have hd : d x = (x^t-1)*(x^(1-t)-1) := by dsimp [d]; ring
      rw [hd]
      refine ⟨mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), ?_⟩
      simpa using mul_le_mul (by linarith : x^t-1 ≤ 1)
        (by linarith : x^(1-t)-1 ≤ 1) (sub_nonneg.mpr hb) zero_le_one
  dsimp only
  rw [he]
  constructor
  · exact cfc_nonneg (fun x hx => (hscalar x hx).1)
  · rw [← cfc_const_one ℝ A]
    exact cfc_mono (fun x hx => (hscalar x hx).2)

set_option maxHeartbeats 800000 in
private theorem cross_norm_bounded {n : ℕ} (A B : Mat n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : A+B ≤ (2 : ℝ) • (1 : Mat n)) {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) :
    ‖crossedHeinz t A B‖ ≤ 2 := by
  let F := fun r : ℝ => CFC.rpow A r + CFC.rpow B r
  let U := fun r : ℝ => F r - 1
  have hU (r : ℝ) (hr : 0 < r) (hqr : 0 < 1-r) : ‖U r‖ ≤ 1 := by
    have hF0 : 0 ≤ F r := add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg
    have hF2 : F r ≤ (2 : ℝ) • (1 : Mat n) := by
      calc
        F r ≤ ((1-r) • (1 : Mat n) + r • A) +
              ((1-r) • (1 : Mat n) + r • B) :=
          add_le_add (pow_tangent A hA hr hqr) (pow_tangent B hB hr hqr)
        _ = (2*(1-r)) • (1 : Mat n) + r • (A+B) := by
          rw [smul_add, two_mul, add_smul]
          abel
        _ ≤ (2*(1-r)) • (1 : Mat n) + r • ((2 : ℝ) • (1 : Mat n)) :=
          add_le_add_right
            (show r • (A+B) ≤ r • ((2 : ℝ) • (1 : Mat n)) from
              smul_le_smul_of_nonneg_left hS hr.le) ((2*(1-r)) • (1 : Mat n))
        _ = _ := by rw [smul_smul, ← add_smul]; congr 1; ring
    have hlo : -(1 : Mat n) ≤ F r - 1 := by
      apply le_sub_iff_add_le.mpr
      rwa [neg_add_cancel]
    have hhi : F r - 1 ≤ (1 : Mat n) := by
      apply sub_le_iff_le_add.mpr
      rwa [← two_smul ℝ (1 : Mat n)]
    exact contraction ((IsSelfAdjoint.of_nonneg hF0).sub (IsSelfAdjoint.one (Mat n))).isHermitian hlo hhi
  let DA := (1-CFC.rpow A t)*(1-CFC.rpow A (1-t))
  let DB := (1-CFC.rpow B t)*(1-CFC.rpow B (1-t))
  let V : Mat n := 1-DA-DB
  have hDA : 0 ≤ DA ∧ DA ≤ 1 :=
    defect_bounds A hA ((le_add_of_nonneg_right hB).trans hS) ht hq
  have hDB : 0 ≤ DB ∧ DB ≤ 1 :=
    defect_bounds B hB ((le_add_of_nonneg_left hA).trans hS) ht hq
  have hV : ‖V‖ ≤ 1 := by
    apply contraction
    · have hVsa := ((IsSelfAdjoint.one (Mat n)).sub (IsSelfAdjoint.of_nonneg hDA.1)).sub
        (IsSelfAdjoint.of_nonneg hDB.1)
      exact hVsa.isHermitian
    · dsimp [V]
      apply le_sub_iff_add_le.mpr
      calc -1+DB ≤ 0 := by simpa using add_le_add_left hDB.2 (-1 : Mat n)
           _ ≤ 1-DA := sub_nonneg.mpr hDA.2
    · exact (sub_le_self _ hDB.1).trans (sub_le_self _ hDA.1)
  have hid : crossedHeinz t A B = U t * U (1-t) + V := by
    simp only [crossedHeinz, U, F, V, DA, DB]
    noncomm_ring
  rw [hid]
  calc
    ‖U t * U (1-t) + V‖ ≤ ‖U t * U (1-t)‖ + ‖V‖ := norm_add_le _ _
    _ ≤ ‖U t‖ * ‖U (1-t)‖ + ‖V‖ := add_le_add_left (norm_mul_le _ _) _
    _ ≤ 1*1+1 := add_le_add
      (mul_le_mul (hU t ht hq) (hU (1-t) hq (by linarith)) (norm_nonneg _) zero_le_one) hV
    _ = 2 := by norm_num

private theorem cross_norm {n : ℕ} (A B : Mat n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) : ‖crossedHeinz t A B‖ ≤ ‖A+B‖ := by
  by_cases hS : A+B = 0
  · have ha : A = 0 := le_antisymm (hS ▸ le_add_of_nonneg_right hB) hA
    have hb : B = 0 := by simpa [ha] using hS
    subst A
    subst B
    simp only [crossedHeinz, CFC.zero_rpow ht.ne', CFC.zero_rpow hq.ne',
      zero_mul, add_zero, norm_zero, le_refl]
  · have hn : 0 < ‖A+B‖ := norm_pos_iff.mpr hS
    let c : ℝ := 2/‖A+B‖
    have hc : 0 < c := div_pos (by norm_num) hn
    have hcs : c * ‖A+B‖ = 2 := div_mul_cancel₀ _ hn.ne'
    have hscaled : c • A + c • B ≤ (2 : ℝ) • (1 : Mat n) := by
      rw [← smul_add, ← Algebra.algebraMap_eq_smul_one]
      apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num)
        (smul_nonneg hc.le (add_nonneg hA hB))).mp
      rw [norm_smul, Real.norm_of_nonneg hc.le, hcs]
    have h := cross_norm_bounded (c • A) (c • B) (smul_nonneg hc.le hA)
      (smul_nonneg hc.le hB) hscaled ht hq
    rw [cross_scale A B hA hB ht hq hc, norm_smul, Real.norm_of_nonneg hc.le, ← hcs] at h
    exact le_of_mul_le_mul_left h hc


/-- Reindex the spectral basis so the real diagonal is decreasing on Fin n. -/
private theorem ordered_spectral {n : ℕ} {H : Mat n} (hH : H.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ),
      Antitone a ∧ H = U.val * diagonal (fun i => (a i : ℂ)) * U.valᴴ ∧
      (∀ i, a i = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) := by
  classical
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans
      (spectralIndex n)
  let W := hH.eigenvectorUnitary
  let U : Mat n := fun i j => W.val i (e j)
  let a := fun i : Fin n => hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
  have ha (i : Fin n) : a i = hH.eigenvalues (e i) := by
    simp [a, e, Matrix.IsHermitian.eigenvalues, spectralIndex]
  have hright : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun W.prop.1 (e i)) (e j)
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] at he
    change (∑ k, star (W.val k (e i)) * W.val k (e j)) = _
    simpa [Matrix.one_apply] using he
  have hleft : U * Uᴴ = 1 := by
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun W.prop.2 i) j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] at he
    change (∑ k, W.val i (e k) * star (W.val j (e k))) = _
    exact (e.sum_comp (fun k => W.val i k * star (W.val j k))).trans he
  refine ⟨⟨U, hright, hleft⟩, a, fun i j hij => hH.eigenvalues₀_antitone hij, ?_, fun _ => rfl⟩
  have hd := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hd
  have hentry (V : Mat n) (x : Fin n → ℂ) (i j : Fin n) :
      (V * diagonal x * Vᴴ) i j = ∑ k, V i k * x k * star (V j k) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  ext i j
  have he := congrFun (congrFun hd i) j
  simp only [hentry,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at he ⊢
  rw [he]
  simp only [U, ha]
  exact (e.sum_comp _).symm

private theorem sv_unitary_right {n : ℕ} (A U : Mat n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (i : Fin (Fintype.card (Fin n))) :
    singularValuesSorted (A*U) i = singularValuesSorted A i := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  rw [← singularValuesSorted_conjTranspose (A*U) i, conjTranspose_mul,
      singularValuesSorted_unitary_mul _ _ hU', singularValuesSorted_conjTranspose]

private theorem sv_diag_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a)
    (i : Fin (Fintype.card (Fin n))) :
    singularValuesSorted (U.val * diagonal (fun j => (a j : ℂ)) * U.valᴴ) i =
      a (Fin.cast (Fintype.card_fin n) i) := by
  rw [sv_unitary_right _ _ (by simpa [Matrix.star_eq_conjTranspose] using
    (star U).prop), singularValuesSorted_unitary_mul _ _ U.prop]
  have hd := singularValuesSorted_diagonal_of_antitone_perm a ha (Equiv.refl _)
    (by simpa using hs) i
  exact hd.trans (congrArg a (Fin.ext rfl))

private theorem sv_cfc_sqrt_sq {n : ℕ} (S : Mat n) (hS : S.PosSemidef)
    (i : Fin (Fintype.card (Fin n))) :
    singularValuesSorted (CFC.sqrt S) i ^ 2 = singularValuesSorted S i := by
  obtain ⟨U, a, ha, hD, hEig⟩ := ordered_spectral hS.isHermitian
  have ha0 (j : Fin n) : 0 ≤ a j := by
    rw [hEig]
    simpa only [Matrix.IsHermitian.eigenvalues, spectralIndex, Equiv.symm_apply_apply] using
      hS.eigenvalues_nonneg (spectralIndex n (Fin.cast (Fintype.card_fin n).symm j))
  have hroot : CFC.sqrt S = U.val * diagonal (fun j => (Real.sqrt (a j) : ℂ)) * U.valᴴ := by
    rw [CFC.sqrt_eq_rpow]
    change CFC.rpow S (1/2) = _
    rw [rpow_spectral hS U a hD]
    simp [Real.sqrt_eq_rpow]
  rw [hroot, sv_diag_conj U _ (fun _ => Real.sqrt_nonneg _) (fun _ _ hij => Real.sqrt_le_sqrt (ha hij)),
    hD, sv_diag_conj U a ha0 ha, Real.sq_sqrt (ha0 _)]

private theorem sv_cont {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    Continuous (fun M : Mat n => singularValuesSorted M i) := by
  have hE : Continuous (fun M : Mat n =>
      (isHermitian_conjTranspose_mul_self M).eigenvalues₀ i) := by
    rw [continuous_iff_continuousAt]
    intro M
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hg : Continuous (fun X : Mat n => ‖Matrix.toEuclideanCLM
        (n := Fin n) (𝕜 := ℂ) (Xᴴ*X - Mᴴ*M)‖) := by
      simp only [Matrix.l2_opNorm_toEuclideanCLM]
      fun_prop
    have hlim := hg.continuousAt (x := M)
    simp only [ContinuousAt, sub_self, map_zero, norm_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) (fun X => ?_)
    rw [Real.dist_eq]
    exact D5.S3.SpectralTopology.HermitianEigenvaluePerturbation.abs_eigenvalues0_sub_le_norm
      (isHermitian_conjTranspose_mul_self X) (isHermitian_conjTranspose_mul_self M) i
  rw [show (fun M : Mat n => singularValuesSorted M i) =
      Real.sqrt ∘ (fun M : Mat n => (isHermitian_conjTranspose_mul_self M).eigenvalues₀ i) by
    funext M
    exact sv_gram M i]
  exact Real.continuous_sqrt.comp hE

private theorem prefix_cont {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun M : Mat n => prefixProduct M k hk) := by
  unfold prefixProduct
  exact continuous_finsetProd _ fun _ _ => sv_cont _

set_option maxHeartbeats 600000 in
private theorem midpoint {n : ℕ} (hn : 0 < n) : UniversalWeakLog n (1/2) := by
  intro A B hA hB k _ hk
  let S := A+B
  let C := crossedHeinz (1/2) A B
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have hX : IsSelfAdjoint X := .of_nonneg (CFC.sqrt_nonneg A)
  have hY : IsSelfAdjoint Y := .of_nonneg (CFC.sqrt_nonneg B)
  have hC : C = X*Y+Y*X := by
    simp only [C, crossedHeinz, X, Y, CFC.sqrt_eq_rpow]
    norm_num
  have hCs : IsSelfAdjoint C := by
    rw [hC]
    change star (X*Y+Y*X) = X*Y+Y*X
    simp [star_mul, hX.star_eq, hY.star_eq, add_comm]
  have hplus : S+C = (X+Y)*(X+Y) := by
    have ha : X*X=A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hb : Y*Y=B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    change A+B+C = _
    rw [hC, ← ha, ← hb]
    noncomm_ring
  have hminus : S-C = (X-Y)*(X-Y) := by
    have ha : X*X=A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hb : Y*Y=B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    change A+B-C = _
    rw [hC, ← ha, ← hb]
    noncomm_ring
  have hlo : -S ≤ C := by
    rw [Matrix.le_iff, sub_neg_eq_add, add_comm C S, hplus]
    have hXY : (X+Y)ᴴ = X+Y := (hX.add hY).star_eq
    simpa only [hXY] using Matrix.posSemidef_conjTranspose_mul_self (X+Y)
  have hhi : C ≤ S := by
    rw [Matrix.le_iff, hminus]
    have hXY : (X-Y)ᴴ = X-Y := (hX.sub hY).star_eq
    simpa only [hXY] using Matrix.posSemidef_conjTranspose_mul_self (X-Y)
  have hδbound (δ : ℝ) (hδ : 0 < δ) : prefixProduct C k hk ≤ prefixProduct (S+δ • 1) k hk := by
    let T : Mat n := S+δ • 1
    have hT : IsStrictlyPositive T := shifted_strict S (add_nonneg hA.nonneg hB.nonneg) hδ
    let R := CFC.sqrt T
    let R' := CFC.rpow T (-(1/2) : ℝ)
    let K := R'*C*R'
    have hRs : IsSelfAdjoint R' := .of_nonneg CFC.rpow_nonneg
    have hTid : R'*T*R'=1 := CFC.conjugate_rpow_neg_one_half T hT
    have hRR' : R*R'=1 := by
      simp only [R, R', CFC.sqrt_eq_rpow, CFC.rpow_eq_pow]
      rw [← CFC.rpow_add hT.isUnit, add_neg_cancel, CFC.rpow_zero T hT.nonneg]
    have hR'R : R'*R=1 := by
      simp only [R, R', CFC.sqrt_eq_rpow, CFC.rpow_eq_pow]
      rw [← CFC.rpow_add hT.isUnit, neg_add_cancel, CFC.rpow_zero T hT.nonneg]
    have hST : S ≤ T := le_add_of_nonneg_right (smul_nonneg hδ.le zero_le_one)
    have hK : ‖K‖ ≤ 1 := by
      apply contraction
      · simpa [K, ← Matrix.star_eq_conjTranspose, hRs.star_eq] using
          isHermitian_conjTranspose_mul_mul R' hCs.isHermitian
      · rw [Matrix.le_iff]
        have h := (Matrix.le_iff.mp ((neg_le_neg hST).trans hlo)).conjTranspose_mul_mul_same R'
        have he : R' * (C + T) * R' = K + 1 := by
          rw [mul_add, add_mul, hTid]
        have hstar : R'ᴴ = R' := hRs.star_eq
        rw [hstar, sub_neg_eq_add, he] at h
        rwa [sub_neg_eq_add]
      · rw [Matrix.le_iff]
        have h := (Matrix.le_iff.mp (hhi.trans hST)).conjTranspose_mul_mul_same R'
        have he : R'*(T-C)*R'=1-K := by rw [mul_sub, sub_mul, hTid]
        simpa [← Matrix.star_eq_conjTranspose, hRs.star_eq, he] using h
    have hfact : C = R*K*R := by
      calc C = (R*R')*C*(R'*R) := by rw [hRR', hR'R, one_mul, mul_one]
           _ = R*K*R := by simp [K, mul_assoc]
    have hpK : prefixProduct K k hk ≤ 1 := by
      letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      unfold prefixProduct
      calc
        _ ≤ ∏ _ : Fin k, (1 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => singularValuesSorted_nonneg _ _)
          intro i _
          exact ((singularValuesSorted_antitone K (Fin.zero_le _)).trans_eq
            (sv_cap K hn)).trans hK
        _ = 1 := by simp
    have hpR : prefixProduct R k hk ^ 2 = prefixProduct T k hk := by
      unfold prefixProduct
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun _ _ => sv_cfc_sqrt_sq T hT.posDef.posSemidef _
    calc
      prefixProduct C k hk ≤ prefixProduct (R*K) k hk * prefixProduct R k hk :=
        hfact.symm ▸ prefix_mul (R*K) R hk
      _ ≤ (prefixProduct R k hk * prefixProduct K k hk) * prefixProduct R k hk :=
        mul_le_mul_of_nonneg_right (prefix_mul R K hk) (prefix_nonneg R hk)
      _ ≤ prefixProduct R k hk ^ 2 := by
        rw [pow_two]
        have h := mul_le_mul_of_nonneg_left hpK (prefix_nonneg R hk)
        simpa using mul_le_mul_of_nonneg_right h (prefix_nonneg R hk)
      _ = prefixProduct T k hk := hpR
  have hc : Continuous (fun δ : ℝ => prefixProduct (S+δ • (1 : Mat n)) k hk) :=
    (prefix_cont hk).comp (by fun_prop)
  have hlim : Tendsto (fun δ : ℝ => prefixProduct (S+δ • (1 : Mat n)) k hk)
      (𝓝[>] (0 : ℝ)) (𝓝 (prefixProduct S k hk)) := by
    have h := hc.continuousAt (x := (0 : ℝ))
    have h' := h.continuousWithinAt (s := Set.Ioi (0 : ℝ)).tendsto
    simpa only [zero_smul, add_zero] using h'
  exact ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun δ hδ => hδbound δ hδ))


private def mix (c d l : ℝ) (z : ℂ) : Mat 2 :=
  !![((l*c+(1-l)*d : ℝ) : ℂ), (↑(c-d) : ℂ)*z;
    (↑(c-d) : ℂ)*star z, (((1-l)*c+l*d : ℝ) : ℂ)]

private theorem mix_spectral (W : Matrix.unitaryGroup (Fin 2) ℂ)
    (c d : ℝ) :
    W.val * diagonal ![(c : ℂ), (d : ℂ)] * W.valᴴ =
    mix c d (Complex.normSq (W.val 0 0)) (W.val 0 0 * star (W.val 1 0)) := by
  have hW : W.val * W.valᴴ = 1 := W.prop.2
  have hV : W.valᴴ * W.val = 1 := W.prop.1
  have hrow (i j : Fin 2) :
      W.val i 0 * star (W.val j 0) + W.val i 1 * star (W.val j 1) = (1 : Mat 2) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hW i) j
  have hcol :
      star (W.val 0 0) * W.val 0 0 + star (W.val 1 0) * W.val 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV 0) 0
  have h00 : W.val 0 0 * star (W.val 0 0) = (↑(Complex.normSq (W.val 0 0)) : ℂ) := by
    simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj' (W.val 0 0)
  have h11 : W.val 1 0 * star (W.val 1 0) = 1 - (↑(Complex.normSq (W.val 0 0)) : ℂ) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← h00]
    simpa [mul_comm, add_comm] using hcol
  have h01 : W.val 0 1 * star (W.val 1 1) = -(W.val 0 0 * star (W.val 1 0)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [add_comm, Matrix.one_apply] using hrow 0 1
  have h10 : W.val 1 1 * star (W.val 0 1) = -(W.val 1 0 * star (W.val 0 0)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [add_comm, Matrix.one_apply] using hrow 1 0
  have h0d : W.val 0 1 * star (W.val 0 1) = 1 - (↑(Complex.normSq (W.val 0 0)) : ℂ) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← h00]
    simpa [add_comm] using hrow 0 0
  have h1d : W.val 1 1 * star (W.val 1 1) = (↑(Complex.normSq (W.val 0 0)) : ℂ) := by
    have h := hrow 1 1
    rw [h11] at h
    simp only [Matrix.one_apply, if_pos rfl, if_true] at h
    linear_combination h
  have e (i j : Fin 2) :
      (W.val * diagonal ![(c : ℂ), (d : ℂ)] * W.valᴴ) i j =
      (W.val i 0 * (c : ℂ)) * star (W.val j 0) +
        (W.val i 1 * (d : ℂ)) * star (W.val j 1) := by
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Matrix.ext
  intro i j
  rw [e]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [mix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, star_mul, star_star]
  · linear_combination (c : ℂ)*h00+(d : ℂ)*h0d
  · linear_combination (d : ℂ)*h01
  · linear_combination (d : ℂ)*h10
  · linear_combination (c : ℂ)*h11+(d : ℂ)*h1d

private theorem mix_overlap (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    let l := Complex.normSq (W.val 0 0)
    let z := W.val 0 0 * star (W.val 1 0)
    0 ≤ l ∧ l ≤ 1 ∧ z * star z = (↑(l*(1-l)) : ℂ) := by
  dsimp only
  have hw : W.valᴴ * W.val = 1 := W.prop.1
  have hs := congrFun (congrFun hw 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
    if_pos rfl, if_true] at hs
  have hnorm (i : Fin 2) : star (W.val i 0) * W.val i 0 =
      (↑(Complex.normSq (W.val i 0)) : ℂ) := by
    simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.conj_mul' (W.val i 0)
  rw [hnorm 0, hnorm 1] at hs
  have hr := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hr
  refine ⟨Complex.normSq_nonneg _, by linarith [Complex.normSq_nonneg (W.val 1 0)], ?_⟩
  have h := hnorm 0
  have h' := hnorm 1
  rw [show 1-Complex.normSq (W.val 0 0)=Complex.normSq (W.val 1 0) by linarith]
  rw [Complex.ofReal_mul, star_mul, star_star, ← h, ← h']
  ring

private def scalarCross (t x y : ℝ) : ℝ := x^t*y^(1-t) + y^t*x^(1-t)

private theorem scalar_cross_bounds (t x y : ℝ) (ht : 0 < t) (hq : 0 < 1-t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ scalarCross t x y ∧ scalarCross t x y ≤ x+y := by
  constructor
  · unfold scalarCross
    positivity
  · have h₁ := Real.geom_mean_le_arith_mean2_weighted ht.le hq.le hx hy (by ring : t+(1-t)=1)
    have h₂ := Real.geom_mean_le_arith_mean2_weighted ht.le hq.le hy hx (by ring : t+(1-t)=1)
    unfold scalarCross
    linarith

private theorem two_det_algebra (ap aq bp bq cp cq dp dq l : ℝ) (z : ℂ)
    (hz : z * star z = (↑(l*(1-l)) : ℂ)) :
    (diagonal ![(ap : ℂ), (bp : ℂ)] * mix cq dq l z +
      mix cp dp l z * diagonal ![(aq : ℂ), (bq : ℂ)]).det =
     (↑(l*(ap*cq+aq*cp)*(bp*dq+bq*dp)+(1-l)*(ap*dq+aq*dp)*(bp*cq+bq*cp) -
        l*(1-l)*(ap-bp)*(aq-bq)*(cp-dp)*(cq-dq)) : ℂ) := by
  simp only [Matrix.det_fin_two, mix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one] at hz ⊢
  linear_combination
    -(((ap : ℂ)*(↑cq-↑dq)+(↑cp-↑dp)*↑bq) *
      ((bp : ℂ)*(↑cq-↑dq)+(↑cp-↑dp)*↑aq))*hz

private theorem two_sum_det (a b c d l : ℝ) (z : ℂ)
    (hz : z * star z = (↑(l*(1-l)) : ℂ)) :
    (diagonal ![(a : ℂ), (b : ℂ)] + mix c d l z).det =
      (↑(l*(a+c)*(b+d)+(1-l)*(a+d)*(b+c)) : ℂ) := by
  simp only [Matrix.det_fin_two, mix, Matrix.add_apply, Matrix.diagonal_apply,
    Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, if_true, if_false, if_pos rfl, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at hz ⊢
  linear_combination -((↑c-↑d)^2 : ℂ)*hz

private theorem cross_conj_unitary {n : ℕ} (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (W : Matrix.unitaryGroup (Fin n) ℂ) (t : ℝ) :
    crossedHeinz t (W.valᴴ*A*W.val) (W.valᴴ*B*W.val) =
      W.valᴴ * crossedHeinz t A B * W.val := by
  have hnA := (hA.conjTranspose_mul_mul_same W.val).nonneg
  have hnB := (hB.conjTranspose_mul_mul_same W.val).nonneg
  have hWW : W.val * W.valᴴ = 1 := W.prop.2
  have hmul (X Y : Mat n) :
      (W.valᴴ * X * W.val) * (W.valᴴ * Y * W.val) = W.valᴴ * (X * Y) * W.val := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.val W.valᴴ (Y * W.val), hWW, Matrix.one_mul]
  simp only [crossedHeinz, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real hnA, CFC.rpow_eq_cfc_real hnB,
    CFC.rpow_eq_cfc_real hA.nonneg, CFC.rpow_eq_cfc_real hB.nonneg, Matrix.cfc_conj_unitary',
    hmul, Matrix.mul_add, Matrix.add_mul]

private theorem det_unitary_conj {n : ℕ} (M : Mat n)
    (W : Matrix.unitaryGroup (Fin n) ℂ) :
    (W.valᴴ*M*W.val).det = M.det := by
  have hW : W.val * W.valᴴ = 1 := W.prop.2
  rw [det_mul_comm (W.valᴴ*M) W.val, ← Matrix.mul_assoc, hW, Matrix.one_mul]

private theorem dim_two_det (A B : Mat 2) (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) :
    ‖(crossedHeinz t A B).det‖ ≤ ‖(A+B).det‖ := by
  classical
  obtain ⟨U, e, he, hD, heig⟩ := ordered_spectral hA.isHermitian
  let A' := U.valᴴ * A * U.val
  let B' := U.valᴴ * B * U.val
  have hA' : A'.PosSemidef := hA.conjTranspose_mul_mul_same _
  have hB' : B'.PosSemidef := hB.conjTranspose_mul_mul_same _
  have hA'd : A' = diagonal (fun i => (e i : ℂ)) := by
    have hu : U.valᴴ * U.val = 1 := U.prop.1
    let D := diagonal (fun i => (e i : ℂ))
    change U.valᴴ * A * U.val = D
    rw [hD]
    change U.valᴴ * (U.val * D * U.valᴴ) * U.val = D
    calc
      _ = (U.valᴴ * U.val) * D * (U.valᴴ * U.val) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hu, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨W, f, hf, hW, hfig⟩ := ordered_spectral hB'.isHermitian
  let a := e 0
  let b := e 1
  let c := f 0
  let d := f 1
  let l := Complex.normSq (W.val 0 0)
  let z := W.val 0 0 * star (W.val 1 0)
  have hEig (H : Mat 2) (s : H.PosSemidef) (i : Fin (Fintype.card (Fin 2))) :
      0 ≤ s.isHermitian.eigenvalues₀ i := by
    simpa [Matrix.IsHermitian.eigenvalues, spectralIndex] using
      s.eigenvalues_nonneg ((spectralIndex 2) i)
  have ha : 0 ≤ a := by change 0 ≤ e 0; rw [heig]; apply hEig A hA
  have hb : 0 ≤ b := by change 0 ≤ e 1; rw [heig]; apply hEig A hA
  have hc : 0 ≤ c := by change 0 ≤ f 0; rw [hfig]; apply hEig B' hB'
  have hd : 0 ≤ d := by change 0 ≤ f 1; rw [hfig]; apply hEig B' hB'
  have hab : b ≤ a := he (by decide : (0 : Fin 2) ≤ 1)
  have hcd : d ≤ c := hf (by decide : (0 : Fin 2) ≤ 1)
  have hA'pow (r : ℝ) : CFC.rpow A' r = diagonal ![(↑(a^r) : ℂ), (↑(b^r) : ℂ)] := by
    let I : Matrix.unitaryGroup (Fin 2) ℂ := 1
    rw [rpow_spectral hA' I e (by simpa [I] using hA'd) r]
    simp only [I, OneMemClass.coe_one, conjTranspose_one, one_mul, mul_one]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hB'pow (r : ℝ) : CFC.rpow B' r = mix (c^r) (d^r) l z := by
    rw [rpow_spectral hB' W f hW]
    have hv : (fun i => (↑(f i ^ r) : ℂ)) = ![(↑(c^r) : ℂ), (↑(d^r) : ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact mix_spectral W (c^r) (d^r)
  obtain ⟨hl, hl1, hz⟩ := mix_overlap W
  change 0 ≤ l at hl
  change l ≤ 1 at hl1
  change z*star z = (↑(l*(1-l)) : ℂ) at hz
  let q := 1-t
  have hsum (r : ℝ) (hr : 0 ≤ r) : r^t*r^q = r := by
    rw [← Real.rpow_add_of_nonneg hr ht.le hq.le, show t+q=1 by dsimp [q]; ring, Real.rpow_one]
  let E := (a^t-b^t)*(a^q-b^q)*(c^t-d^t)*(c^q-d^q)
  let F := l*scalarCross t a c*scalarCross t b d +
    (1-l)*scalarCross t a d*scalarCross t b c
  let D := l*(a+c)*(b+d)+(1-l)*(a+d)*(b+c)
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hb hab ht.le))
      (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hq.le)))
      (sub_nonneg.mpr (Real.rpow_le_rpow hd hcd ht.le)))
      (sub_nonneg.mpr (Real.rpow_le_rpow hd hcd hq.le))
  have hE : E ≤ a*c := by
    have hAB : (a^t-b^t)*(a^q-b^q) ≤ a := by
      calc
        (a^t-b^t)*(a^q-b^q) ≤ a^t*a^q :=
          mul_le_mul (sub_le_self _ (Real.rpow_nonneg hb _))
            (sub_le_self _ (Real.rpow_nonneg hb _))
            (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hq.le)) (Real.rpow_nonneg ha _)
        _ = a := hsum a ha
    have hCD : (c^t-d^t)*(c^q-d^q) ≤ c := by
      calc
        (c^t-d^t)*(c^q-d^q) ≤ c^t*c^q :=
          mul_le_mul (sub_le_self _ (Real.rpow_nonneg hd _))
            (sub_le_self _ (Real.rpow_nonneg hd _))
            (sub_nonneg.mpr (Real.rpow_le_rpow hd hcd hq.le)) (Real.rpow_nonneg hc _)
        _ = c := hsum c hc
    dsimp only [E]
    rw [mul_assoc ((a^t-b^t)*(a^q-b^q))]
    exact mul_le_mul hAB hCD (mul_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hd hcd ht.le))
      (sub_nonneg.mpr (Real.rpow_le_rpow hd hcd hq.le))) ha
  obtain ⟨hac0, hac⟩ := scalar_cross_bounds t a c ht hq ha hc
  obtain ⟨hbd0, hbd⟩ := scalar_cross_bounds t b d ht hq hb hd
  obtain ⟨had0, had⟩ := scalar_cross_bounds t a d ht hq ha hd
  obtain ⟨hbc0, hbc⟩ := scalar_cross_bounds t b c ht hq hb hc
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hF : F ≤ D := by
    dsimp [F,D]
    simpa only [mul_assoc] using
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hac hbd hbd0 (by positivity)) hl)
        (mul_le_mul_of_nonneg_left (mul_le_mul had hbc hbc0 (by positivity)) (sub_nonneg.mpr hl1))
  have hcut : l*(1-l)*E ≤ D := by
    calc
      l*(1-l)*E ≤ l*(1-l)*(a*c) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ (1-l)*(a*c) := by
        have h := mul_le_mul_of_nonneg_right hl1 (show 0 ≤ (1-l)*(a*c) by positivity)
        simpa [mul_assoc] using h
      _ ≤ D := by
        have hf' : a*c ≤ (a+d)*(b+c) := by
          nlinarith [mul_nonneg ha hb, mul_nonneg hd hb, mul_nonneg hd hc]
        calc
          (1-l)*(a*c) ≤ (1-l)*((a+d)*(b+c)) :=
            mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr hl1)
          _ ≤ D := by
            unfold D
            rw [← mul_assoc]
            exact le_add_of_nonneg_left (by positivity)
  have hCdet : (crossedHeinz t A' B').det = (↑(F-l*(1-l)*E) : ℂ) := by
    unfold crossedHeinz
    rw [hA'pow t, hA'pow (1-t), hB'pow t, hB'pow (1-t)]
    rw [two_det_algebra _ _ _ _ _ _ _ _ _ _ hz]
    dsimp [F, E, scalarCross, q]
    congr 1
    ring
  have hSdet : (A'+B').det = (D : ℂ) := by
    have hA1 := hA'pow 1
    have hB1 := hB'pow 1
    rw [CFC.rpow_eq_pow, CFC.rpow_one _ hA'.nonneg] at hA1
    rw [CFC.rpow_eq_pow, CFC.rpow_one _ hB'.nonneg] at hB1
    rw [hA1, hB1]
    simpa [Real.rpow_one,D] using two_sum_det a b c d l z hz
  have hCp : crossedHeinz t A' B' = U.valᴴ * crossedHeinz t A B * U.val :=
    cross_conj_unitary A B hA hB U t
  have hSp : A'+B' = U.valᴴ*(A+B)*U.val := by simp [A',B',mul_add,add_mul]
  rw [hCp, det_unitary_conj] at hCdet
  rw [hSp, det_unitary_conj] at hSdet
  rw [hCdet,hSdet,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (hF0.trans hF)]
  exact abs_le.mpr ⟨by linarith, sub_le_self _ (by positivity) |>.trans hF⟩

private theorem dim_two {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) : UniversalWeakLog 2 t := by
  intro A B hA hB k hk0 hk
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · simp only [prefixProduct, Fin.prod_univ_one]
    change singularValuesSorted (crossedHeinz t A B) ⟨0, by decide⟩ ≤
      singularValuesSorted (A+B) ⟨0, by decide⟩
    rw [sv_cap _ (by decide : 0 < 2), sv_cap _ (by decide : 0 < 2)]
    exact cross_norm A B hA.nonneg hB.nonneg ht hq
  · simpa only [prefix_all] using dim_two_det A B hA hB ht hq


private def inclusion (m d : ℕ) : Matrix (Fin (m+d)) (Fin m) ℂ :=
  (1 : Mat (m+d)).submatrix id (Fin.castAdd d)

private theorem inclusion_iso (m d : ℕ) :
    (inclusion m d)ᴴ * inclusion m d = 1 :=
  Matrix.submatrix_one_isometry (R := ℂ) Function.bijective_id (Fin.castAdd_injective m d)

private def pad {m : ℕ} (d : ℕ) (M : Mat m) : Mat (m+d) :=
  inclusion m d * M * (inclusion m d)ᴴ

private theorem pad_psd {m d : ℕ} {M : Mat m} (hM : M.PosSemidef) :
    (pad d M).PosSemidef := hM.mul_mul_conjTranspose_same _

private theorem pad_star {m : ℕ} (d : ℕ) (M : Mat m) :
    (pad d M)ᴴ = pad d Mᴴ := by
  simp only [pad, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem pad_mul {m : ℕ} (d : ℕ) (M N : Mat m) :
    pad d M * pad d N = pad d (M*N) := by
  simp only [pad, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inclusion m d)ᴴ (inclusion m d), inclusion_iso, Matrix.one_mul]

private theorem pad_add {m : ℕ} (d : ℕ) (M N : Mat m) :
    pad d M + pad d N = pad d (M+N) := by
  simp only [pad, Matrix.mul_add, Matrix.add_mul]

private theorem pad_cross {m : ℕ} (d : ℕ) (A B : Mat m)
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) :
    crossedHeinz t (pad d A) (pad d B) = pad d (crossedHeinz t A B) := by
  have hp (M : Mat m) (hM : M.PosSemidef) {r : ℝ} (hr : 0 < r) :
      CFC.rpow (pad d M) r = pad d (CFC.rpow M r) :=
    corner_rpow (inclusion m d) (inclusion_iso m d) M hM hr
  simp only [crossedHeinz, hp A hA ht, hp B hB ht, hp A hA hq, hp B hB hq, pad_mul, pad_add]

private theorem pad_blocks {m : ℕ} (d : ℕ) (M : Mat m) :
    pad d M = reindex (finSumFinEquiv : Fin m ⊕ Fin d ≃ Fin (m+d)) finSumFinEquiv
      (fromBlocks M 0 0 (0 : Mat d)) := by
  have hleft (i j : Fin m) : inclusion m d (Fin.castAdd d i) j = if i=j then 1 else 0 := by
    simp [inclusion, Matrix.one_apply, (Fin.castAdd_injective m d).eq_iff]
  have hright (i : Fin d) (j : Fin m) : inclusion m d (Fin.natAdd m i) j = 0 := by
    have hne : Fin.natAdd m i ≠ Fin.castAdd d j := by
      intro h
      have hval : m + i.val = j.val := congrArg Fin.val h
      omega
    simp [inclusion, Matrix.one_apply, hne]
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin d ≃ Fin (m+d)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin d ≃ Fin (m+d)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [pad, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, hleft, hright, ite_mul, mul_ite]

private theorem ordered_pad_eigs {m : ℕ} (d : ℕ) (M : Mat m) (hM : M.PosSemidef)
    (i : Fin m) :
    (pad_psd (d := d) hM).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin (m+d)).symm (Fin.castAdd d i)) =
      hM.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) := by
  classical
  let a : Fin m → ℝ := fun j =>
    hM.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
  let b := Fin.append a (fun _ : Fin d => (0 : ℝ))
  have ha (j : Fin m) : 0 ≤ a j := by
    simpa [a, Matrix.IsHermitian.eigenvalues, spectralIndex] using
      hM.eigenvalues_nonneg ((spectralIndex m)
        (Fin.cast (Fintype.card_fin m).symm j))
  have haord : Antitone a := fun _ _ h => hM.isHermitian.eigenvalues₀_antitone h
  have hB : Antitone b := by
    intro i j
    refine Fin.addCases (motive := fun i => i ≤ j → b j ≤ b i) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive := fun j => Fin.castAdd d i ≤ j → b j ≤ b (Fin.castAdd d i))
        ?_ ?_ j
      · intro j hij
        simpa only [b, Fin.append_left] using haord (show i ≤ j from hij)
      · intro j _
        simpa only [b, Fin.append_left, Fin.append_right] using ha i
    · intro i
      refine Fin.addCases (motive := fun j => Fin.natAdd m i ≤ j → b j ≤ b (Fin.natAdd m i))
        ?_ ?_ j
      · intro j hij
        have h : m + i.val ≤ j.val := hij
        omega
      · intro j _
        simp only [b, Fin.append_right, le_refl]
  let e : Fin m ⊕ Fin d ≃ Fin (m+d) := finSumFinEquiv
  have hchar : (pad d M).charpoly = ∏ j : Fin (m+d), (Polynomial.X - Polynomial.C (b j : ℂ)) := by
    rw [pad_blocks, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero,hM.isHermitian.charpoly_eq, ← e.prod_comp, Fintype.prod_sum_type]
    have hprod : (∏ j : Fin m, (Polynomial.X - Polynomial.C (a j : ℂ))) =
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (hM.isHermitian.eigenvalues j : ℂ)) := by
      let s : Fin m ≃ Fin m :=
        (finCongr (Fintype.card_fin m).symm).trans
          (spectralIndex m)
      rw [← s.prod_comp (fun j : Fin m =>
        Polynomial.X - Polynomial.C (hM.isHermitian.eigenvalues j : ℂ))]
      simp [a,s,Matrix.IsHermitian.eigenvalues, spectralIndex]
    simpa [b,e,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,hprod]
  let e₀ := finCongr (Fintype.card_fin (m+d))
  let b₀ (j : Fin (Fintype.card (Fin (m+d)))) := b (e₀ j)
  have hchar₀ : (pad d M).charpoly =
      ∏ j : Fin (Fintype.card (Fin (m+d))), (Polynomial.X - Polynomial.C (b₀ j : ℂ)) :=
    hchar.trans (e₀.prod_comp (fun i => Polynomial.X - Polynomial.C (b i : ℂ))).symm
  let hH := (pad_psd (d := d) hM).isHermitian
  have hs :
      ((pad d M).charpoly.roots.map (RCLike.re : ℂ → ℝ)).sort (· ≥ ·) =
        List.ofFn hH.eigenvalues₀ :=
    hH.sort_roots_charpoly_eq_eigenvalues₀
  rw [hchar₀, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hs
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, ← Multiset.map_map,
    Function.comp_def, RCLike.ofReal_re, Complex.ofReal_re, Fin.univ_val_map,
    Multiset.map_coe, List.map_ofFn, Multiset.coe_sort] at hs
  have hSort : (List.ofFn b₀).mergeSort (fun a b => decide (a ≥ b)) = List.ofFn b₀ := by
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (show Antitone b₀ from fun _ _ h => hB h).sortedGE_ofFn
  change (List.ofFn b₀).mergeSort (fun a b => decide (a ≥ b)) = _ at hs
  rw [hSort] at hs
  have he := congrFun (List.ofFn_injective hs) (e₀.symm (Fin.castAdd d i))
  have hi : e₀.symm (Fin.castAdd d i) = Fin.cast (Fintype.card_fin (m+d)).symm (Fin.castAdd d i) :=
    Fin.ext rfl
  have he' : hH.eigenvalues₀ (e₀.symm (Fin.castAdd d i)) = a i := by
    simpa only [b₀, Equiv.apply_symm_apply, b, Fin.append_left] using he.symm
  rw [hi] at he'
  exact he'

private theorem pad_prefix {m : ℕ} (d : ℕ) (M : Mat m) :
    prefixProduct (pad d M) m (by omega) = prefixProduct M m le_rfl := by
  unfold prefixProduct
  apply Finset.prod_congr rfl
  intro j _
  rw [sv_gram, sv_gram]
  have hgram : (pad d M)ᴴ * pad d M = pad d (Mᴴ*M) := by
    rw [pad_star, pad_mul]
  have hM : (Mᴴ*M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hG := isHermitian_conjTranspose_mul_self (pad d M)
  have hP := (pad_psd (d := d) hM).isHermitian
  have hc : ((pad d M)ᴴ * pad d M).charpoly = (pad d (Mᴴ*M)).charpoly :=
    congrArg Matrix.charpoly hgram
  have he : hG.eigenvalues = hP.eigenvalues :=
    (hG.eigenvalues_eq_eigenvalues_iff hP).2 hc
  have he₀ : hG.eigenvalues₀ = hP.eigenvalues₀ := by
    funext i
    simpa only [Matrix.IsHermitian.eigenvalues, spectralIndex, Equiv.symm_apply_apply] using
      congrFun he (spectralIndex (m+d) i)
  rw [show (isHermitian_conjTranspose_mul_self (pad d M)).eigenvalues₀ = hP.eigenvalues₀
    from he₀]
  have hs := ordered_pad_eigs d (Mᴴ*M) hM j
  have h₁ : (Fin.cast (Fintype.card_fin (m+d)).symm (Fin.castAdd d j) :
      Fin (Fintype.card (Fin (m+d)))) = ⟨j.val, by simpa using j.isLt.trans_le (Nat.le_add_right m d)⟩ :=
    Fin.ext rfl
  have h₂ : (Fin.cast (Fintype.card_fin m).symm j : Fin (Fintype.card (Fin m))) =
      ⟨j.val, by simpa using j.isLt⟩ := Fin.ext rfl
  simpa only [h₁, h₂] using congrArg Real.sqrt hs

private theorem excludes_nonmidpoint {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht : 0 < t) (hq : 0 < 1-t) (hm : t ≠ 1/2) :
    ¬ UniversalWeakLog n t := by
  obtain ⟨A,B,hA,hB,hgap⟩ := crossedDeterminantCounterexample ht hq hm
  have he : 3 + (n-3) = n := by omega
  rw [← he]
  intro h
  have hh := h (pad (n-3) A) (pad (n-3) B) (pad_psd hA) (pad_psd hB)
    3 (by decide) (by omega)
  rw [pad_cross (n-3) A B hA hB ht hq,pad_add,pad_prefix,pad_prefix,prefix_all,prefix_all] at hh
  exact (not_le_of_gt hgap) hh

/-- The complete fixed-dimension classification in Sababheh and Bourin Question 2.5. -/
theorem classify (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    UniversalWeakLog n t ↔ n = 2 ∨ t = 1/2 := by
  have hq : 0 < 1-t := sub_pos.mpr ht1
  constructor
  · intro h
    by_cases hd : n=2
    · exact Or.inl hd
    · by_cases hm : t=1/2
      · exact Or.inr hm
      · exact False.elim (excludes_nonmidpoint (by omega : 3 ≤ n) ht hq hm h)
  · rintro (rfl | rfl)
    · exact dim_two ht hq
    · exact midpoint (by omega)

end D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

