/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attainable single-rebit output readings of a normalized-square beat form a sharp closed disk. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (retainMatrix retainMatrix_apply nextMatrix)

abbrev Frame (ι : Type*) := Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ

private noncomputable def zReadout {ι : Type*} [Fintype ι] (A : Frame ι) : ℝ :=
  (∑ i, A (0, i) (0, i)) - ∑ i, A (1, i) (1, i)

noncomputable def radius (m c : ℝ) : ℝ := c ^ 2 * (m - 2) / (4 + c ^ 2 * (m - 2))

private def sector {ι : Type*} (A : Frame ι) (b : Fin 2) : Matrix ι ι ℝ :=
  A.submatrix (fun i => (b, i)) (fun i => (b, i))

private noncomputable def diagEnergy {ι : Type*} [Fintype ι] (A : Frame ι) (b : Fin 2) : ℝ :=
  ∑ i, A (b, i) (b, i) ^ 2

private noncomputable def offEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Frame ι) (b : Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2

private noncomputable def crossEnergy {ι : Type*} [Fintype ι] (A : Frame ι) : ℝ :=
  ∑ i, ∑ j, A (0, i) (1, j) ^ 2

private theorem retain_symm {ι : Type*} [DecidableEq ι] (c : ℝ) {A : Frame ι}
    (hA : ∀ i j, A j i = A i j) (i j : Fin 2 × ι) :
    retainMatrix c A j i = retainMatrix c A i j := by
  rw [retainMatrix_apply, retainMatrix_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h, hA i j]

private theorem sector_square_trace_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Frame ι} (hA : ∀ i j, A j i = A i j) (b : Fin 2) :
    (sector A b * sector A b).trace = diagEnergy A b + offEnergy A b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sector, Matrix.submatrix_apply]
  simp only [hA, ← pow_two, diagEnergy, offEnergy, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]

private theorem sector_square_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Frame ι} (hA : ∀ i j, A j i = A i j) {a : ℝ} (hdiag : ∀ i, A i i = a)
    (b : Fin 2) :
    (sector A b * sector A b).trace =
      (Fintype.card ι : ℝ) * a ^ 2 + offEnergy A b := by
  simp [sector_square_trace_energy hA b, diagEnergy, hdiag]

private theorem within_retained_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) (b : Fin 2) :
    (∑ i, ∑ j, retainMatrix c A (b, i) (b, j) ^ 2) =
      diagEnergy A b + c ^ 2 * offEnergy A b := by
  simp only [diagEnergy, offEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), retainMatrix_apply, ite_eq_left rfl, add_comm]
  refine congrArg (A (b, i) (b, i) ^ 2 + ·) (Finset.sum_congr rfl fun j hj => ?_)
  have hij : (b, i) ≠ (b, j) :=
    fun h => (Finset.mem_erase.mp hj).1 ((congrArg Prod.snd h).symm)
  rw [retainMatrix_apply, ite_eq_right hij, mul_pow]

private theorem within_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) {a : ℝ} (hdiag : ∀ i, A i i = a) (b : Fin 2) :
    (∑ i, ∑ j, retainMatrix c A (b, i) (b, j) ^ 2) =
      (Fintype.card ι : ℝ) * a ^ 2 + c ^ 2 * offEnergy A b := by
  simp [within_retained_energy c A b, diagEnergy, hdiag]

private theorem cross_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) :
    (∑ i, ∑ j, retainMatrix c A (0, i) (1, j) ^ 2) = c ^ 2 * crossEnergy A := by
  simp only [crossEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : ((0 : Fin 2), i) ≠ (1, j) := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  rw [retainMatrix_apply, ite_eq_right hij, mul_pow]

private theorem zReadout_nextFrame_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : ∀ i j, A j i = A i j) :
    zReadout (nextMatrix c A) =
      (diagEnergy A 0 - diagEnergy A 1 + c ^ 2 * (offEnergy A 0 - offEnergy A 1)) /
        (diagEnergy A 0 + diagEnergy A 1 +
          c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A)) := by
  let R := retainMatrix c A
  let S := R * R
  have hsector (b : Fin 2) :
      (∑ i, S (b, i) (b, i)) =
        (∑ i, ∑ j, R (b, i) (0, j) ^ 2) + ∑ i, ∑ j, R (b, i) (1, j) ^ 2 := by
    simp only [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    simp only [R, retain_symm c hA, ← pow_two]
  have hcross : (∑ i, ∑ j, R (1, i) (0, j) ^ 2) = ∑ i, ∑ j, R (0, i) (1, j) ^ 2 := by
    rw [Finset.sum_comm]
    simp only [R, retain_symm c hA (0, _) (1, _)]
  have h0 := hsector 0
  have h1 := hsector 1
  simp only [R, within_retained_energy c A, cross_retained c A] at h0
  rw [hcross] at h1
  simp only [R, within_retained_energy c A, cross_retained c A] at h1
  have ht : S.trace =
      diagEnergy A 0 + diagEnergy A 1 +
        c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A) := by
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.diag_apply]
    rw [h0, h1]
    ring
  change zReadout (S.trace⁻¹ • S) = _
  simp only [zReadout, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← mul_sub, h0, h1]
  rw [div_eq_inv_mul, ← ht]
  congr 1
  ring

private theorem zReadout_nextFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : ∀ i j, A j i = A i j)
    {a : ℝ} (hdiag : ∀ i, A i i = a) :
    zReadout (nextMatrix c A) =
      c ^ 2 * (offEnergy A 0 - offEnergy A 1) /
        (2 * (Fintype.card ι : ℝ) * a ^ 2 +
          c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A)) := by
  rw [zReadout_nextFrame_energy c hA]
  simp only [diagEnergy, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self, zero_add]
  congr 1
  ring

private theorem energy_balance_eq_one (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) / (p + q) = 1 ↔ 0 < p ∧ q = 0 := by
  by_cases hsum : p + q = 0
  · have hpzero : p = 0 := by linarith
    have hqzero : q = 0 := by linarith
    simp [hpzero, hqzero]
  rw [div_eq_iff hsum]
  constructor
  · intro heq
    have hqzero : q = 0 := by linarith
    have hpos := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hsum)
    exact ⟨by simpa [hqzero] using hpos, hqzero⟩
  · rintro ⟨_, rfl⟩
    ring

private theorem positive_baseline_ratio (t B K p q : ℝ)
    (ht : 0 < t) (hB : 0 < B) (hK : 0 < K) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let d := |p - q|
    let z := t * (p - q) / (B + t * (p + q))
    let r := t * K / (B + t * K)
    let gap := B * (K - d) + t * K * (p + q - d)
    (|z| ≤ r ↔ 0 ≤ gap) ∧ (|z| = r ↔ gap = 0) ∧
    (z = r ↔ q < p ∧ gap = 0) ∧ (z = -r ↔ p < q ∧ gap = 0) ∧
    (gap = 0 ↔ (p = K ∧ q = 0) ∨ (p = 0 ∧ q = K) ∨
      (K < d ∧ B * (d - K) = t * K * (p + q - d))) := by
  dsimp only
  let d := |p - q|
  let z := t * (p - q) / (B + t * (p + q))
  let r := t * K / (B + t * K)
  let gap := B * (K - d) + t * K * (p + q - d)
  have hzd : 0 < B + t * (p + q) := by positivity
  have hrd : 0 < B + t * K := by positivity
  have hr : 0 < r := div_pos (mul_pos ht hK) hrd
  have habs : |z| = t * d / (B + t * (p + q)) := by
    rw [show z = _ from rfl, abs_div, abs_of_pos hzd, abs_mul, abs_of_pos ht]
  have hfactor : t * K * (B + t * (p + q)) - t * d * (B + t * K) = t * gap := by
    unfold gap
    ring
  have hle : |z| ≤ r ↔ 0 ≤ gap := by
    rw [habs, show r = _ from rfl, div_le_div_iff₀ hzd hrd, ← sub_nonneg, hfactor]
    simp [ht]
  have heq : |z| = r ↔ gap = 0 := by
    rw [habs, show r = _ from rfl, div_eq_div_iff hzd.ne' hrd.ne', ← sub_eq_zero,
      ← neg_sub, neg_eq_zero, hfactor]
    simp [ht.ne']
  change (|z| ≤ r ↔ 0 ≤ gap) ∧ (|z| = r ↔ gap = 0) ∧
    (z = r ↔ q < p ∧ gap = 0) ∧ (z = -r ↔ p < q ∧ gap = 0) ∧ _
  refine ⟨hle, heq, ?_, ?_, ?_⟩
  · have hpos : 0 < z ↔ q < p := by
      rw [show z = _ from rfl, div_pos_iff_of_pos_right hzd, mul_pos_iff_of_pos_left ht, sub_pos]
    constructor
    · intro h
      exact ⟨hpos.mp (h ▸ hr), heq.mp (by rw [h, abs_of_pos hr])⟩
    · rintro ⟨h, hg⟩
      simpa only [abs_of_pos (hpos.mpr h)] using heq.mpr hg
  · have hneg : z < 0 ↔ p < q := by
      rw [← neg_pos, show z = _ from rfl, ← neg_div, ← mul_neg,
        div_pos_iff_of_pos_right hzd, mul_pos_iff_of_pos_left ht, neg_sub, sub_pos]
    constructor
    · intro h
      exact ⟨hneg.mp (h ▸ neg_neg_of_pos hr), heq.mp (by rw [h, abs_neg, abs_of_pos hr])⟩
    · rintro ⟨h, hg⟩
      exact neg_eq_iff_eq_neg.mp (by simpa only [abs_of_neg (hneg.mpr h)] using heq.mpr hg)
  · have hd : d ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
    constructor
    · intro hg
      by_cases hdk : d ≤ K
      · have hfirst : 0 ≤ B * (K - d) := mul_nonneg hB.le (sub_nonneg.mpr hdk)
        have hsecond : 0 ≤ t * K * (p + q - d) :=
          mul_nonneg (mul_pos ht hK).le (sub_nonneg.mpr hd)
        have hsum := (add_eq_zero_iff_of_nonneg hfirst hsecond).mp hg
        have hdK := (mul_eq_zero.mp hsum.1).resolve_left hB.ne'
        have hs := (mul_eq_zero.mp hsum.2).resolve_left (mul_pos ht hK).ne'
        dsimp only [d] at hdK hs
        by_cases hpq : p ≤ q
        · rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at hdK hs
          exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hpq))] at hdK hs
          exact Or.inl ⟨by linarith, by linarith⟩
      · refine Or.inr (Or.inr ⟨lt_of_not_ge hdk, ?_⟩)
        nlinarith only [hg]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h⟩)
      · simp [abs_of_pos hK]
      · simp [abs_of_pos hK]
      · nlinarith only [h]

/-- For a nonnegative radius parameter, the signed readout and both radii have
exact comparisons. The positive-baseline endpoints use the balance of both
sector energies in the numerator and denominator. -/
private theorem energy_ratio_endpoints (c D K p q e : ℝ)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) (hK : 0 ≤ K) :
    let t := c ^ 2
    let baseline := 2 * D + t * (2 * e)
    let z := t * (p - q) / (baseline + t * (p + q))
    let retained := t * K / (baseline + t * K)
    let original := t * K / (2 * D + t * K)
    let d := |p - q|
    let gap := baseline * (K - d) + t * K * (p + q - d)
    (|z| ≤ retained ↔ c = 0 ∨ (K = 0 ∧ p = q) ∨ (0 < K ∧ 0 ≤ gap)) ∧
      retained ≤ original ∧
      (retained = original ↔ c = 0 ∨ K = 0 ∨ e = 0) ∧
      (retained < original ↔ c ≠ 0 ∧ 0 < K ∧ e ≠ 0) ∧
      (retained = 0 ↔ c = 0 ∨ K = 0) ∧
      (original = 0 ↔ c = 0 ∨ K = 0) ∧
      (c ≠ 0 → 0 < K →
        (baseline = 0 → retained = 1 ∧ original = 1 ∧
          (z = retained ↔ 0 < p ∧ q = 0) ∧ (z = -retained ↔ p = 0 ∧ 0 < q)) ∧
        (0 < baseline →
          (|z| = retained ↔ gap = 0) ∧ (|z| = original ↔ gap + 2 * t * e * d = 0) ∧
          (z = retained ↔ q < p ∧ gap = 0) ∧ (z = -retained ↔ p < q ∧ gap = 0) ∧
          (gap = 0 ↔ (p = K ∧ q = 0) ∨ (p = 0 ∧ q = K) ∨
            (K < d ∧ baseline * (d - K) = t * K * (p + q - d))))) := by
  dsimp only
  by_cases hc : c = 0
  · simp [hc]
  let t := c ^ 2
  let base := 2 * D + t * (2 * e)
  let z := t * (p - q) / (base + t * (p + q))
  let retained := t * K / (base + t * K)
  let original := t * K / (2 * D + t * K)
  let d := |p - q|
  let gap := base * (K - d) + t * K * (p + q - d)
  have ht : 0 < t := sq_pos_of_ne_zero hc
  have hbase₀ : 0 ≤ base := by dsimp [base]; positivity
  by_cases hKzero : K = 0
  · have hz : z = 0 ↔ p = q := by
      simp only [z, div_eq_zero_iff, mul_eq_zero, ht.ne', false_or, sub_eq_zero]
      exact ⟨fun h => h.elim id (fun hs => by
        have hsum : 0 ≤ t * (p + q) := by positivity
        have hzero : t * (p + q) = 0 := by linarith only [hbase₀, hsum, hs]
        have := (mul_eq_zero.mp hzero).resolve_left ht.ne'
        linarith), Or.inl⟩
    simpa [hKzero, hc, z, t, base] using hz
  have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hKzero)
  have hrdenom : 0 < base + t * K := by positivity
  have hodenom : 0 < 2 * D + t * K := by positivity
  have hn : 0 < t * K := mul_pos ht hKpos
  have hrpos : 0 < retained := div_pos hn hrdenom
  have hopos : 0 < original := div_pos hn hodenom
  have hrle : retained ≤ original := by
    apply (div_le_div_iff₀ hrdenom hodenom).2
    apply mul_le_mul_of_nonneg_left _ hn.le
    have hcros : 0 ≤ t * (2 * e) := by positivity
    dsimp only [base]
    linarith only [hcros]
  have hreq : retained = original ↔ e = 0 := by
    change t * K / (base + t * K) = t * K / (2 * D + t * K) ↔ _
    rw [div_eq_div_iff hrdenom.ne' hodenom.ne', mul_right_inj' hn.ne']
    simp [base, ht.ne']
  have hrlt : retained < original ↔ e ≠ 0 := by simp [lt_iff_le_and_ne, hrle, hreq]
  have hd : d ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
  change (|z| ≤ retained ↔ c = 0 ∨ (K = 0 ∧ p = q) ∨ (0 < K ∧ 0 ≤ gap)) ∧
    retained ≤ original ∧ (retained = original ↔ _) ∧ (retained < original ↔ _) ∧
    (retained = 0 ↔ _) ∧ (original = 0 ↔ _) ∧ _
  simp only [ne_eq, hc, hKzero, hKpos, false_and, true_and, false_or, not_false_eq_true, true_implies]
  refine ⟨?_, hrle, hreq, hrlt, by simp [hrpos.ne'], by simp [hopos.ne'], ?_, ?_⟩
  · by_cases hzero : base = 0
    · have hgap : 0 ≤ gap := by simp [gap, hzero, mul_nonneg hn.le (sub_nonneg.mpr hd)]
      simp only [z, retained, hzero, zero_add, div_self hn.ne', mul_div_mul_left _ _ ht.ne',
        hgap, iff_true]
      by_cases hsum : p + q = 0
      · simp [hsum]
      rw [abs_div, abs_of_nonneg (add_nonneg hp hq),
        div_le_one (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hsum))]
      exact hd
    · exact (positive_baseline_ratio t base K p q ht
        (lt_of_le_of_ne hbase₀ (Ne.symm hzero)) hKpos hp hq).1
  · intro hzero
    change base = 0 at hzero
    have hDzero : D = 0 := by
      have hx : 0 ≤ t * (2 * e) := by positivity
      dsimp only [base] at hzero
      linarith only [hD, hx, hzero]
    have hr : retained = 1 := by simp [retained, hzero, hn.ne']
    have ho : original = 1 := by simp [original, hDzero, hn.ne']
    have hz : z = (p - q) / (p + q) := by
      simpa only [z, hzero, zero_add] using mul_div_mul_left (p - q) (p + q) ht.ne'
    have hfirst := energy_balance_eq_one p q hp hq
    have hsecond : (p - q) / (p + q) = -1 ↔ p = 0 ∧ 0 < q := by
      rw [← neg_inj, ← neg_div, neg_sub, neg_neg, add_comm p q,
        energy_balance_eq_one q p hq hp, and_comm]
    refine ⟨hr, ho, ?_, ?_⟩
    · change z = retained ↔ _
      rwa [hr, hz]
    · change z = -retained ↔ _
      rwa [hr, hz]
  · intro hbase
    change 0 < base at hbase
    have ⟨_, hae, hpos, hneg, hclass⟩ := positive_baseline_ratio t base K p q ht hbase hKpos hp hq
    refine ⟨hae, ?_, hpos, hneg, hclass⟩
    have hzdenom : 0 < base + t * (p + q) := by positivity
    change |z| = original ↔ gap + 2 * t * e * d = 0
    rw [show z = _ from rfl, abs_div, abs_of_pos hzdenom, abs_mul, abs_of_pos ht,
      show original = _ from rfl, div_eq_div_iff hzdenom.ne' hodenom.ne', ← sub_eq_zero,
      ← neg_sub, neg_eq_zero]
    have hfactor : t * K * (base + t * (p + q)) -
        t * d * (2 * D + t * K) = t * (gap + 2 * t * e * d) := by
      dsimp only [gap, base]
      ring
    change _ - t * d * (2 * D + t * K) = 0 ↔ _
    rw [hfactor]
    simp [ht.ne']

private theorem abs_energy_ratio_le (c baseline cap p q e : ℝ)
    (hd : 0 < baseline) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hpmax : p ≤ cap) (hqmax : q ≤ cap) :
    |c ^ 2 * (p - q) / (baseline + c ^ 2 * (p + q + e))| ≤
      c ^ 2 * cap / (baseline + c ^ 2 * cap) := by
  have hgap : |p - q| ≤ cap := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcap := (abs_nonneg (p - q)).trans hgap
  have h := energy_ratio_endpoints c (baseline / 2) cap p q (e / 2)
    (by positivity) hp hq (by positivity) hcap
  have hbase : 2 * (baseline / 2) = baseline := by ring
  have hcross : 2 * (e / 2) = e := by ring
  have hz := h.1.mpr (by
    by_cases hc : c = 0
    · exact Or.inl hc
    by_cases hcz : cap = 0
    · exact Or.inr (Or.inl ⟨hcz, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hcz ▸ hgap) (abs_nonneg _)))⟩)
    apply Or.inr ∘ Or.inr
    refine ⟨lt_of_le_of_ne hcap (Ne.symm hcz), ?_⟩
    have hmass : |p - q| ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hgap))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hmass)))
  have hdenom : c ^ 2 * e + c ^ 2 * (p + q) = c ^ 2 * (p + q + e) := by ring
  simpa only [hbase, hcross, add_assoc, hdenom] using hz.trans h.2.1


/-- The paired-sector purity bounds imply the single-site absolute readout bound
for every real retention. Cross-sector energy contributes only to the denominator. -/
private theorem abs_zReadout_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (c : ℝ) {A : Frame (Fin 2 × n)} (hA : A.PosSemidef)
    {a : ℝ} (ha : 0 < a) (hdiag : ∀ i, A i i = a)
    (hpair : ∀ (b : Fin 2) (j : n), A (b, (0, j)) (b, (1, j)) = 0) :
    |zReadout (nextMatrix c A)| ≤ radius (Fintype.card (Fin 2 × n) : ℝ) c := by
  let m : ℝ := Fintype.card (Fin 2 × n)
  let scale := m * a ^ 2 / 2
  have hm : 2 ≤ m := by
    have hn : 1 ≤ Fintype.card n := Fintype.card_pos
    simpa [m, Fintype.card_prod] using
      (show (2 : ℝ) ≤ 2 * (Fintype.card n : ℝ) by exact_mod_cast Nat.mul_le_mul_left 2 hn)
  have hscale : 0 < scale := by
    have : 0 < m := by linarith
    positivity
  have hsym (i j : Fin 2 × (Fin 2 × n)) : A j i = A i j := by
    simpa using hA.isHermitian.apply i j
  have hpnonneg (b : Fin 2) : 0 ≤ offEnergy A b := by
    unfold offEnergy
    positivity
  have hcross : 0 ≤ 2 * crossEnergy A := by
    unfold crossEnergy
    positivity
  have hp (b : Fin 2) : offEnergy A b ≤ scale * (m - 2) := by
    have hB : (sector A b).PosSemidef := hA.submatrix _
    have htrace : (sector A b).trace = m * a := by
      simp [sector, Matrix.trace, Matrix.diag_apply, hdiag, m, nsmul_eq_mul]
    have hu := trace_mul_self_le_half_trace_sq (sector A b) hB
      (fun y => (hdiag (b, (0, y))).trans (hdiag (b, (1, y))).symm) (hpair b)
    rw [htrace, sector_square_trace hsym hdiag] at hu
    change m * a ^ 2 + offEnergy A b ≤ (m * a) ^ 2 / 2 at hu
    calc
      _ ≤ (m * a) ^ 2 / 2 - m * a ^ 2 := by linarith
      _ = _ := by dsimp [scale]; ring
  rw [zReadout_nextFrame c hsym hdiag]
  change |c ^ 2 * (offEnergy A 0 - offEnergy A 1) /
    (2 * m * a ^ 2 + c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A))| ≤ _
  have hd : 2 * m * a ^ 2 = 4 * scale := by dsimp [scale]; ring
  rw [hd]
  refine (abs_energy_ratio_le c (4 * scale) (scale * (m - 2))
    (offEnergy A 0) (offEnergy A 1) (2 * crossEnergy A) (by positivity)
    (hpnonneg 0) (hpnonneg 1) hcross (hp 0) (hp 1)).trans_eq ?_
  change c ^ 2 * (scale * (m - 2)) / (4 * scale + c ^ 2 * (scale * (m - 2))) = radius m c
  rw [show c ^ 2 * (scale * (m - 2)) = scale * (c ^ 2 * (m - 2)) by ring,
    mul_comm (4 : ℝ) scale, ← mul_add]
  exact mul_div_mul_left _ _ hscale.ne'

private theorem abs_zReadout_le_of_flat {n : ℕ} [DecidableEq (Word n)]
    {A : Matrix (Word (n + 2)) (Word (n + 2)) ℝ}
    (hA : Flat (n + 2) A) (hPSD : A.PosSemidef) (c : ℝ) :
    |zReadout (nextMatrix c A)| ≤ radius ((2 : ℝ) ^ (n + 1)) c := by
  let _ := word_nonempty n
  have hpair (b : Fin 2) (w : Word n) : A (b, (0, w)) (b, (1, w)) = 0 := by
    have hsum := hA.paired_sum_zero b w
    have hsym : A (b, (1, w)) (b, (0, w)) = A (b, (0, w)) (b, (1, w)) := by
      simpa using hPSD.isHermitian.apply (b, (0, w)) (b, (1, w))
    linarith
  have h := abs_zReadout_le (n := Word n) c hPSD
    (a := ((2 : ℝ) ^ (n + 2))⁻¹) (by positivity) hA.diag hpair
  have hcard : (Fintype.card (Fin 2 × Word n) : ℝ) = (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast card_word (n + 1)
  rwa [hcard] at h

/-- The reduced matrix of the first rebit, obtained by tracing out the remaining sites. -/
noncomputable def contract (n : ℕ) (A : Frame (Word n)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun b d => ∑ w, A (b, w) (d, w)

private theorem contract_zReadout (n : ℕ) (A : Frame (Word n)) :
    zReadout A = contract n A 0 0 - contract n A 1 1 := rfl

private theorem contract_mul_localLift (n : ℕ) (A : Frame (Word n))
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract n (A * localLift n O) = contract n A * O := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem contract_localLift_mul (n : ℕ) (A : Frame (Word n))
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract n (localLift n O * A) = O * contract n A := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- A first-site congruence commutes with tracing out the other sites. -/
private theorem contract_local_conj (n : ℕ) (A : Frame (Word n)) (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract n (localLift n O * A * (localLift n O)ᵀ) = O * contract n A * Oᵀ := by
  rw [localLift_transpose, contract_mul_localLift, contract_localLift_mul]

private theorem retain_eq_of_diag {n : ℕ} [DecidableEq (Word n)]
    (c : ℝ) {A : Frame (Word n)} {a : ℝ} (hA : ∀ i, A i i = a) :
    retainMatrix c A = c • A + ((1 - c) * a) • 1 := by
  have hD : diagonal A.diag = a • (1 : Frame (Word n)) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.one_apply, hA, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [retainMatrix, hD, smul_smul]

private theorem retain_local_conj {n : ℕ} [DecidableEq (Word n)]
    (c : ℝ) {A : Frame (Word n)} (hA : Flat (n + 1) A)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    retainMatrix c (localLift n O * A * (localLift n O)ᵀ) =
      localLift n O * retainMatrix c A * (localLift n O)ᵀ := by
  rw [retain_eq_of_diag c (hA.local_conj O hO).diag, retain_eq_of_diag c hA.diag]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    localLift_mul_transpose n O hO]

/-- On the flat product-statistics fiber, the normalized-square update is equivariant
under first-site orthogonal changes, for every real retention parameter. -/
private theorem nextFrame_local_conj {n : ℕ} [DecidableEq (Word n)]
    (c : ℝ) {A : Frame (Word n)} (hA : Flat (n + 1) A)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    nextMatrix c (localLift n O * A * (localLift n O)ᵀ) =
      localLift n O * nextMatrix c A * (localLift n O)ᵀ := by
  let L := localLift n O
  let R := retainMatrix c A
  have hL : Lᵀ * L = 1 := mul_eq_one_comm.mp (localLift_mul_transpose n O hO)
  have hsquare : (L * R * Lᵀ) * (L * R * Lᵀ) = L * (R * R) * Lᵀ := by
    calc
      _ = L * (R * ((Lᵀ * L) * R)) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hL, Matrix.one_mul]
  have htrace : (L * (R * R) * Lᵀ).trace = (R * R).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  unfold nextMatrix
  rw [retain_local_conj c hA O hO]
  change ((L * R * Lᵀ) * (L * R * Lᵀ)).trace⁻¹ • ((L * R * Lᵀ) * (L * R * Lᵀ)) =
    L * ((R * R).trace⁻¹ • (R * R)) * Lᵀ
  rw [hsquare, htrace, Matrix.mul_smul, Matrix.smul_mul]

/-- The updated one-rebit reduced matrix conjugates by the original two-dimensional matrix. -/
private theorem contract_nextFrame_local_conj {n : ℕ} [DecidableEq (Word n)]
    (c : ℝ) {A : Frame (Word n)} (hA : Flat (n + 1) A)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    contract n (nextMatrix c (localLift n O * A * (localLift n O)ᵀ)) =
      O * contract n (nextMatrix c A) * Oᵀ := by
  rw [nextFrame_local_conj c hA O hO, contract_local_conj]

noncomputable section
/-- The two blocks are a Wootters rank-two state and the uniform state. -/
private def endpoint (n : ℕ) : Frame (Word n) :=
  fun i j => if i.1 = j.1 then
    if i.1 = 0 then (1/2 : ℝ) * phaseDensity n i.2 j.2
    else ((2 : ℝ) ^ (n+1))⁻¹ * (1 : Matrix (Word n) (Word n) ℝ) i.2 j.2
  else 0

private theorem endpoint_diag (n : ℕ) (i : Fin 2 × Word n) :
    endpoint n i i = ((2 : ℝ) ^ (n+1))⁻¹ := by
  simp only [endpoint, phase_density_diag, Matrix.one_apply,
    ite_true, mul_one]
  split
  · rw [pow_succ]
    field_simp
  · rfl

private theorem endpoint_cross (n : ℕ) : crossEnergy (endpoint n) = 0 := by
  simp [crossEnergy, endpoint]

private theorem endpoint_symm (n : ℕ) (i j : Fin 2 × Word n) :
    endpoint n j i = endpoint n i j := by
  have h (l r : Word n) : phaseDensity n r l = phaseDensity n l r := by
    simpa using (phase_density_posSemidef n).isHermitian.apply l r
  by_cases hij : i.1 = j.1
  · rw [endpoint, endpoint, ite_eq_left hij.symm, ite_eq_left hij, ← hij]
    split
    · exact congrArg ((1 / 2 : ℝ) * ·) (h i.2 j.2)
    · simp [Matrix.one_apply, eq_comm]
  · simp [endpoint, hij, Ne.symm hij]

private theorem endpoint_form (n : ℕ) (v : Fin 2 × Word n → ℝ) :
    v ⬝ᵥ (endpoint n *ᵥ v) =
      (1 / 2 : ℝ) * ((fun w => v (0,w)) ⬝ᵥ
        (phaseDensity n *ᵥ fun w => v (0,w))) +
      ((2 : ℝ) ^ (n+1))⁻¹ * ∑ w, v (1,w)^2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, endpoint]
  simp only [Fin.reduceEq, ite_true, ite_false, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  simp only [Matrix.one_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single w]
    · simp
      ring
    · intro j _ h
      simp [Ne.symm h]
    · simp

private theorem endpoint_posSemidef (n : ℕ) : (endpoint n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun v => ?_⟩
  · simpa [star_trivial] using endpoint_symm n i j
  · rw [star_trivial, endpoint_form]
    have hp := (phase_density_posSemidef n).dotProduct_mulVec_nonneg (fun w => v (0,w))
    rw [star_trivial] at hp
    positivity

private theorem product_vector_norm (n : ℕ) (u : Fin n → Fin 2 → ℝ) :
    (∑ w, productVector n u w ^ 2) = ∏ j, (u j 0 ^ 2 + u j 1 ^ 2) := by
  induction n with
  | zero => simp [productVector]
  | succ n ih =>
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_succ]
    simp only [productVector, mul_pow, ← Finset.mul_sum]
    rw [ih]
    ring

private theorem endpoint_flat (n : ℕ) : Flat (n+1) (endpoint n) := by
  intro u
  rw [endpoint_form]
  let v := fun j : Fin n => u j.succ
  have hv (b : Fin 2) :
      (fun w : Word n => productVector (n+1) u (b,w)) =
        u 0 b • productVector n v := rfl
  rw [hv 0, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  have h1 (w : Word n) : productVector (n+1) u (1,w) =
        u 0 1 * productVector n v w := rfl
  simp_rw [h1]
  rw [phase_density_product, Fin.prod_univ_succ, pow_succ]
  simp only [smul_eq_mul, mul_pow, ← Finset.mul_sum, product_vector_norm]
  change 1/2 * (u 0 0 * (u 0 0 * (((2 : ℝ)^n)⁻¹ * _))) + _ = _
  rw [mul_inv]
  ring

private theorem endpoint_uniform_off (n : ℕ) : offEnergy (endpoint n) 1 = 0 := by
  unfold offEnergy
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [endpoint, Ne.symm hji]

private theorem endpoint_phase_off (n : ℕ) :
    offEnergy (endpoint (n + 1)) 0 =
      (1 / 8 : ℝ) -
        (2 : ℝ) ^ (n + 1) * (((2 : ℝ) ^ ((n + 1) + 1))⁻¹) ^ 2 := by
  let B := phaseDensity (n + 1)
  have hblock : sector (endpoint (n + 1)) 0 = (1 / 2 : ℝ) • B := by
    ext i j
    simp [endpoint, sector, B, smul_eq_mul]
  have hsum := sector_square_trace (endpoint_symm (n+1)) (endpoint_diag (n+1)) 0
  rw [hblock, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsum
  change (((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (phaseDensity (n+1) * phaseDensity (n+1))).trace = _ at hsum
  rw [phase_density_sq, smul_smul, Matrix.trace_smul, phase_density_trace] at hsum
  have hsize : (Fintype.card (Word (n + 1)) : ℝ) = (2 : ℝ) ^ (n+1) := by
    exact_mod_cast card_word (n + 1)
  rw [hsize] at hsum
  norm_num only [smul_eq_mul, mul_one] at hsum
  linarith

private theorem endpoint_readout (n : ℕ) (c : ℝ) :
    zReadout (nextMatrix c (endpoint (n+1))) =
      radius ((2 : ℝ) ^ (n+1)) c := by
  rw [zReadout_nextFrame c (endpoint_symm (n+1)) (endpoint_diag (n+1)),
      endpoint_phase_off n, endpoint_uniform_off (n+1), endpoint_cross (n+1)]
  have hsize : (Fintype.card (Word (n + 1)) : ℝ) = (2 : ℝ) ^ (n+1) := by
    exact_mod_cast card_word (n + 1)
  rw [hsize, pow_succ (2 : ℝ) (n+1)]
  set m : ℝ := (2 : ℝ) ^ (n+1)
  have hm : m ≠ 0 := by positivity
  have henergy : 1 / 8 - m * (m*2)⁻¹ ^ 2 = (m-2) / (8*m) := by
    field_simp
    ring
  have hbase : 2*m*(m*2)⁻¹ ^ 2 = 4 / (8*m) := by
    field_simp
    norm_num
  rw [henergy, hbase]
  simp only [sub_zero, mul_zero, add_zero, radius]
  rw [← mul_div_assoc, ← add_div, div_div_div_cancel_right₀]
  exact mul_ne_zero (by norm_num) hm

private theorem retain_mix_uniform {ι : Type*} [DecidableEq ι]
    (A : Frame ι) (a c t : ℝ) (hdiag : ∀ i, A i i = a) :
    retainMatrix c (t • A + (1 - t) • (a • 1)) = retainMatrix (c*t) A := by
  ext i j
  rw [retainMatrix_apply, retainMatrix_apply]
  by_cases h : i = j
  · subst j
    simp [hdiag, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [h, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem nextFrame_mix_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Frame ι) (a c t : ℝ) (hdiag : ∀ i, A i i = a) :
    nextMatrix c (t • A + (1 - t) • (a • 1)) =
      nextMatrix (c*t) A := by
  simp only [nextMatrix, retain_mix_uniform A a c t hdiag]

private noncomputable def interpolatedEndpoint (n : ℕ) (t : ℝ) : Frame (Word n) :=
  t • endpoint n + (1-t) • ((((2 : ℝ)^(n+1))⁻¹) • 1)

private theorem interpolatedEndpoint_flat (n : ℕ) (t : ℝ) :
    Flat (n+1) (interpolatedEndpoint n t) := by
  intro u
  have he := endpoint_flat n u
  let v := productVector (n+1) u
  change v ⬝ᵥ (interpolatedEndpoint n t *ᵥ v) = _
  have hnorm : v ⬝ᵥ v = ∏ j, (u j 0 ^ 2 + u j 1 ^ 2) := by
    simpa only [v, dotProduct, ← pow_two] using product_vector_norm (n+1) u
  simp only [interpolatedEndpoint, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hnorm]
  change v ⬝ᵥ (endpoint n *ᵥ v) = _ at he
  rw [he]
  ring

private theorem interpolatedEndpoint_posSemidef (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (interpolatedEndpoint n t).PosSemidef := by
  apply ((endpoint_posSemidef n).smul ht.1).add
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ ((2 : ℝ)^(n+1))⁻¹)).smul
    (sub_nonneg.mpr ht.2)

private theorem interpolatedEndpoint_readout (n : ℕ) (c t : ℝ) :
    zReadout (nextMatrix c (interpolatedEndpoint (n+1) t)) =
      radius ((2 : ℝ) ^ (n+1)) (c*t) := by
  rw [interpolatedEndpoint, nextFrame_mix_uniform _ _ _ _ (endpoint_diag (n+1)), endpoint_readout]

private theorem endpoint_retained_cross (n : ℕ) (c : ℝ)
    (i j : Fin 2 × Word n) (h : i.1 ≠ j.1) :
    retainMatrix c (endpoint n) i j = 0 := by
  have hij : i ≠ j := fun e => h (congrArg Prod.fst e)
  simp [retainMatrix_apply, endpoint, hij, h]

private theorem interpolatedEndpoint_output_cross (n : ℕ) (c t : ℝ)
    (i j : Fin 2 × Word n) (h : i.1 ≠ j.1) :
    nextMatrix c (interpolatedEndpoint n t) i j = 0 := by
  rw [interpolatedEndpoint, nextFrame_mix_uniform _ _ _ _ (endpoint_diag n)]
  simp only [nextMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  suffices h0 : ∑ k, retainMatrix (c*t) (endpoint n) i k *
      retainMatrix (c*t) (endpoint n) k j = 0 by rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : i.1 = k.1
  · rw [endpoint_retained_cross n _ k j (e ▸ h), mul_zero]
  · rw [endpoint_retained_cross n _ i k e, zero_mul]

end

private theorem radial_attainment (m c r : ℝ) (hm : 2 ≤ m) (hr : 0 ≤ r)
    (hrmax : r ≤ radius m c) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, radius m (c*t) = r := by
  let s := c^2 * (m-2)
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hm)
  change r ≤ s / (4 + s) at hrmax
  have hdn : 0 < 4+s := by linarith
  have hlt : r < 1 := hrmax.trans_lt ((div_lt_iff₀ hdn).2 (by linarith))
  by_cases hz : s = 0
  · have hr0 : r = 0 := le_antisymm (by simpa [hz] using hrmax) hr
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [radius, hr0]⟩
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hpos : 0 < s * (1-r) := mul_pos hs' (sub_pos.mpr hlt)
    let q := 4*r/(s*(1-r))
    have hq : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hr) hpos.le
    have hq1 : q ≤ 1 := by
      have h := (le_div_iff₀ hdn).1 hrmax
      apply (div_le_iff₀ hpos).2
      nlinarith
    let t := Real.sqrt q
    have ht : t^2 = q := Real.sq_sqrt hq
    have ht0 : 0 ≤ t := Real.sqrt_nonneg q
    have ht1 : t ≤ 1 := by nlinarith
    refine ⟨t, ⟨ht0,ht1⟩, ?_⟩
    have hst : (c*t)^2*(m-2) = s*q := by
      rw [mul_pow, ht]
      dsimp [s]
      ring
    have hsq : s*q = 4*r / (1-r) := by
      dsimp [q]
      field_simp
    unfold radius
    rw [hst, hsq]
    have hd' : 0 < 4 + 4*r/(1-r) := by positivity
    apply (div_eq_iff hd'.ne').2
    field_simp
    ring

private def rotation (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, -t; t, s]

private theorem rotation_orthogonal (s t : ℝ) (hn : s^2+t^2=1) :
    rotation s t * (rotation s t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private theorem real_rotation_for_axis (x z : ℝ) (hzx : x^2+z^2=1) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x ∧ s^2-t^2=z := by
  have hzmin : -1 ≤ z := by nlinarith
  by_cases h : z = -1
  · have hx0 : x = 0 := by rw [h] at hzx; nlinarith
    exact ⟨0, 1, by norm_num, by simp [hx0], by simp [h]⟩
  · have hlt : 0 < (1+z)/2 := by
      have hz' := lt_of_le_of_ne hzmin (Ne.symm h)
      linarith
    let s := Real.sqrt ((1+z)/2)
    have hs2 : s^2=(1+z)/2 := Real.sq_sqrt hlt.le
    have hs : 0<s := Real.sqrt_pos.2 hlt
    let t := x/(2*s)
    have hst : 2*s*t=x := by
      dsimp [t]
      field_simp
    have ht2 : t^2=(1-z)/2 := by
      have hd : (2*s)^2 ≠ 0 := by positivity
      show (x/(2*s))^2 = _
      rw [div_pow]
      apply (div_eq_iff hd).2
      rw [mul_pow, hs2]
      nlinarith
    exact ⟨s, t, by linarith, hst, by linarith⟩


noncomputable section

def xComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 1 + M 1 0
def zComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 - M 1 1

private theorem rotate_x (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    xComponent (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * xComponent M + (2*s*t) * zComponent M := by
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

private theorem rotate_z (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    zComponent (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * zComponent M - (2*s*t) * xComponent M := by
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

private theorem zComponent_contract (n : ℕ) (A : Frame (Word n)) :
    zComponent (contract n A) = zReadout A := contract_zReadout n A

private theorem endpoint_x_zero (n : ℕ) (c t : ℝ) :
    xComponent (contract n (nextMatrix c (interpolatedEndpoint n t))) = 0 := by
  unfold xComponent contract
  have hp (w : Word n) :=
    interpolatedEndpoint_output_cross n c t (0,w) (1,w) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
  have hm (w : Word n) :=
    interpolatedEndpoint_output_cross n c t (1,w) (0,w) (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1))
  simp only [hp, hm, Finset.sum_const_zero, add_zero]

private theorem radius_nonneg (m c : ℝ) (hm : 2 ≤ m) : 0 ≤ radius m c := by
  have hm' : 0 ≤ m-2 := sub_nonneg.mpr hm
  unfold radius
  positivity

private theorem two_le_word_size (n : ℕ) : 2 ≤ (2 : ℝ) ^ (n+1) := by
  rw [pow_succ']
  have : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  linarith

private theorem realize_word_axis (x z r : ℝ) (hr : 0 < r) (h : r^2=x^2+z^2) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x/r ∧ s^2-t^2=z/r := by
  apply real_rotation_for_axis
  rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero _ hr.ne')]

/-- The reachable one-rebit output readings on the uniform product fiber form a closed disk. -/
theorem reaches_iff_disk (n : ℕ) (c x z : ℝ) :
    let readout := fun A : Frame (Word (n+1)) =>
      let reduced := contract (n+1) (nextMatrix c A)
      (xComponent reduced, zComponent reduced)
    (∃ A : Frame (Word (n+1)), Flat (n+2) A ∧ A.PosSemidef ∧
      (readout A).1 = x ∧ (readout A).2 = z) ↔
    x^2+z^2 ≤ radius ((2 : ℝ)^(n+1)) c ^ 2 := by
  constructor
  · rintro ⟨A,hA,hPSD,hx,hz⟩
    change xComponent (contract (n+1) (nextMatrix c A)) = x at hx
    change zComponent (contract (n+1) (nextMatrix c A)) = z at hz
    let r := Real.sqrt (x^2+z^2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2=x^2+z^2 := Real.sq_sqrt (by positivity)
    have hsize := two_le_word_size n
    have hnonneg := radius_nonneg _ c hsize
    by_cases hr : r = 0
    · nlinarith [sq_nonneg (radius ((2 : ℝ)^(n+1)) c)]
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hsigned : r^2=(-x)^2+z^2 := by rw [neg_sq, hr2]
    obtain ⟨s,t,hn,hs,ht⟩ := realize_word_axis (-x) z r hrpos hsigned
    let O := rotation s t
    have hO := rotation_orthogonal s t hn
    let B := localLift (n+1) O * A * (localLift (n+1) O)ᵀ
    obtain ⟨hB,hBPSD⟩ := hA.local_conj_posSemidef hPSD O hO
    have hbound := abs_zReadout_le_of_flat hB hBPSD c
    have hread : zReadout (nextMatrix c B) = r := by
      rw [← zComponent_contract (n+1)]
      dsimp only [B]
      rw [contract_nextFrame_local_conj c hA O hO]
      change zComponent (rotation s t * contract (n+1) (nextMatrix c A) * (rotation s t)ᵀ) = _
      rw [rotate_z, hx, hz, hs, ht]
      field_simp
      nlinarith
    rw [hread, abs_of_nonneg hr0] at hbound
    nlinarith
  · intro h
    let r := Real.sqrt (x^2+z^2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2=x^2+z^2 := Real.sq_sqrt (by positivity)
    have hsize := two_le_word_size n
    have hnonneg := radius_nonneg _ c hsize
    have hrbound : r ≤ radius ((2 : ℝ)^(n+1)) c := by nlinarith
    obtain ⟨w,hw,hwval⟩ := radial_attainment ((2 : ℝ)^(n+1)) c r hsize hr0 hrbound
    let A := interpolatedEndpoint (n+1) w
    have hA : Flat (n+2) A := interpolatedEndpoint_flat (n+1) w
    have hPSD : A.PosSemidef := interpolatedEndpoint_posSemidef (n+1) hw
    have hx : xComponent (contract (n+1) (nextMatrix c A)) = 0 := endpoint_x_zero (n+1) c w
    have hz : zComponent (contract (n+1) (nextMatrix c A)) = r := by
      rw [zComponent_contract]
      exact (interpolatedEndpoint_readout n c w).trans hwval
    by_cases hr : r = 0
    · have hx0 : x=0 := by nlinarith [sq_nonneg z]
      have hz0 : z=0 := by nlinarith [sq_nonneg x]
      exact ⟨A,hA,hPSD,hx.trans hx0.symm,hz.trans (hr.trans hz0.symm)⟩
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    obtain ⟨s,t,hn,hs,ht⟩ := realize_word_axis x z r hrpos hr2
    let O := rotation s t
    have hO := rotation_orthogonal s t hn
    let B := localLift (n+1) O * A * (localLift (n+1) O)ᵀ
    obtain ⟨hB,hBPSD⟩ := hA.local_conj_posSemidef hPSD O hO
    refine ⟨B,hB,hBPSD,?_,?_⟩
    · dsimp only [B]
      rw [contract_nextFrame_local_conj c hA O hO]
      change xComponent (rotation s t * contract (n+1) (nextMatrix c A) * (rotation s t)ᵀ) = _
      rw [rotate_x, hx, hz, hs]
      field_simp
      ring
    · dsimp only [B]
      rw [contract_nextFrame_local_conj c hA O hO]
      change zComponent (rotation s t * contract (n+1) (nextMatrix c A) * (rotation s t)ᵀ) = _
      rw [rotate_z, hx, hz, ht]
      field_simp
      ring

end

private theorem crossEnergy_eq_zero_iff {ι : Type*} [Fintype ι] (A : Frame ι) :
    crossEnergy A = 0 ↔ ∀ i j, A (0, i) (1, j) = 0 := by
  rw [crossEnergy, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff]

/-- The exact readout of a symmetric frame, with the radius and endpoint
classification when the two sectors have equal diagonal energy. -/
theorem actual_cross_energy_endpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : A.IsSymm) (U : ℝ) :
    let slice (b : Fin 2) := A.submatrix (fun i => (b, i)) (fun i => (b, i))
    let diagonal (b : Fin 2) := ∑ i, A (b, i) (b, i) ^ 2
    let capEnergy := U - diagonal 0
    let cross := ∑ i, ∑ j, A (0, i) (1, j) ^ 2
    let baseline := diagonal 0 + diagonal 1 + c ^ 2 * (2 * cross)
    let retained := c ^ 2 * capEnergy / (baseline + c ^ 2 * capEnergy)
    let original := c ^ 2 * capEnergy / (2 * diagonal 0 + c ^ 2 * capEnergy)
    let readout := (∑ i, nextMatrix c A (0, i) (0, i)) - ∑ i, nextMatrix c A (1, i) (1, i)
    let p := (slice 0 * slice 0).trace - diagonal 0
    let q := (slice 1 * slice 1).trace - diagonal 1
    let d := |p - q|
    let gap := baseline * (capEnergy - d) + c ^ 2 * capEnergy * (p + q - d)
    readout = (diagonal 0 - diagonal 1 + c ^ 2 * (p - q)) / (baseline + c ^ 2 * (p + q)) ∧
    (c = 0 → (readout = 0 ↔ diagonal 0 = diagonal 1)) ∧
    (c ≠ 0 → baseline = 0 → readout = (p - q) / (p + q)) ∧
    (diagonal 0 = diagonal 1 → 0 ≤ capEnergy →
      (|readout| ≤ retained ↔ c = 0 ∨ (capEnergy = 0 ∧ p = q) ∨ (0 < capEnergy ∧ 0 ≤ gap)) ∧
      retained ≤ original ∧
      (retained = original ↔ c = 0 ∨ capEnergy = 0 ∨ (∀ i j, A (0, i) (1, j) = 0)) ∧
      (retained < original ↔ c ≠ 0 ∧ 0 < capEnergy ∧ (∃ i j, A (0, i) (1, j) ≠ 0)) ∧
      (retained = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (original = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (c ≠ 0 → 0 < capEnergy →
        (baseline = 0 → retained = 1 ∧ original = 1 ∧
          (readout = retained ↔ 0 < p ∧ q = 0) ∧ (readout = -retained ↔ p = 0 ∧ 0 < q)) ∧
        (0 < baseline →
          (|readout| = retained ↔ gap = 0) ∧
          (|readout| = original ↔ gap + 2 * c ^ 2 * cross * d = 0) ∧
          (readout = retained ↔ q < p ∧ gap = 0) ∧ (readout = -retained ↔ p < q ∧ gap = 0) ∧
          (gap = 0 ↔ (p = capEnergy ∧ q = 0) ∨ (p = 0 ∧ q = capEnergy) ∨
            (capEnergy < d ∧ baseline * (d - capEnergy) = c ^ 2 * capEnergy * (p + q - d)))))) := by
  intro slice diagonal capEnergy cross baseline retained original readout p q d gap
  have h0 : 0 ≤ diagonal 0 := by dsimp [diagonal]; positivity
  have h1 : 0 ≤ diagonal 1 := by dsimp [diagonal]; positivity
  have he : 0 ≤ cross := by dsimp [cross]; positivity
  have hs (i j : Fin 2 × ι) : A j i = A i j := hA.apply i j
  have hEnergy (b : Fin 2) : (slice b * slice b).trace - diagonal b = offEnergy A b := by
    change (sector A b * sector A b).trace - diagEnergy A b = offEnergy A b
    rw [sector_square_trace_energy hs b, add_sub_cancel_left]
  have hz : readout = (diagonal 0 - diagonal 1 + c ^ 2 * (p - q)) /
      (baseline + c ^ 2 * (p + q)) := by
    change zReadout (nextMatrix c A) = _
    rw [zReadout_nextFrame_energy c hs]
    dsimp only [p, q]
    rw [hEnergy 0, hEnergy 1]
    change _ = _ / (diagEnergy A 0 + diagEnergy A 1 + c ^ 2 * (2 * crossEnergy A) +
      c ^ 2 * (offEnergy A 0 + offEnergy A 1))
    congr 1
    ring
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro hc
    rw [hz]
    simp only [baseline, hc, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.elim id (fun hsum => by linarith), Or.inl⟩
  · intro hc hbase
    have hcross : 0 ≤ c ^ 2 * (2 * cross) := by positivity
    have hsum : diagonal 0 + diagonal 1 + c ^ 2 * (2 * cross) = 0 := hbase
    have hbal : diagonal 0 = diagonal 1 := by linarith
    rw [hz, hbal, sub_self, zero_add, hbase, zero_add]
    exact mul_div_mul_left (p - q) (p + q) (pow_ne_zero 2 hc)
  · intro hbal hK
    have hOff (b : Fin 2) : 0 ≤ offEnergy A b := by unfold offEnergy; positivity
    have hCore := energy_ratio_endpoints c (diagonal 0) capEnergy (offEnergy A 0) (offEnergy A 1)
      (crossEnergy A) h0 (hOff 0) (hOff 1) he hK
    have hCrossNe : crossEnergy A ≠ 0 ↔ ∃ i j, A (0, i) (1, j) ≠ 0 := by
      simp only [ne_eq, crossEnergy_eq_zero_iff A, not_forall]
    simp only [hCrossNe, crossEnergy_eq_zero_iff A] at hCore
    have hb : baseline = 2 * diagonal 0 + c ^ 2 * (2 * crossEnergy A) := by
      change diagonal 0 + diagonal 1 + c ^ 2 * (2 * crossEnergy A) = _
      rw [← hbal, two_mul (diagonal 0)]
    have hp : p = offEnergy A 0 := hEnergy 0
    have hq : q = offEnergy A 1 := hEnergy 1
    have hc : cross = crossEnergy A := rfl
    simpa only [hz, ← hbal, sub_self, zero_add, hb, hp, hq, retained, original, d, gap, hc]
      using hCore

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
