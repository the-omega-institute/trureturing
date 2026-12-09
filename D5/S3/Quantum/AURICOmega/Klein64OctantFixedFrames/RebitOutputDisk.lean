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

private theorem sector_square_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Frame ι} (hA : ∀ i j, A j i = A i j) {a : ℝ} (hdiag : ∀ i, A i i = a)
    (b : Fin 2) :
    (sector A b * sector A b).trace =
      (Fintype.card ι : ℝ) * a ^ 2 + offEnergy A b := by
  calc
    _ = ∑ i, ∑ j, A (b, i) (b, j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sector, Matrix.submatrix_apply]
      simp only [hA, ← pow_two]
    _ = ∑ i, (a ^ 2 + ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_comm]
    _ = _ := by
      simp only [offEnergy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem within_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) {a : ℝ} (hdiag : ∀ i, A i i = a) (b : Fin 2) :
    (∑ i, ∑ j, retainMatrix c A (b, i) (b, j) ^ 2) =
      (Fintype.card ι : ℝ) * a ^ 2 + c ^ 2 * offEnergy A b := by
  calc
    _ = ∑ i, (a ^ 2 + c ^ 2 * ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [retainMatrix_apply, ite_eq_left rfl, hdiag, add_comm]
      rw [Finset.mul_sum]
      refine congrArg (a ^ 2 + ·) (Finset.sum_congr rfl fun j hj => ?_)
      have hij : (b, i) ≠ (b, j) :=
        fun h => (Finset.mem_erase.mp hj).1 ((congrArg Prod.snd h).symm)
      rw [retainMatrix_apply, ite_eq_right hij, mul_pow]
    _ = _ := by
      simp only [offEnergy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum]

private theorem cross_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) :
    (∑ i, ∑ j, retainMatrix c A (0, i) (1, j) ^ 2) = c ^ 2 * crossEnergy A := by
  simp only [crossEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : ((0 : Fin 2), i) ≠ (1, j) := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  rw [retainMatrix_apply, ite_eq_right hij, mul_pow]

private theorem zReadout_nextFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : ∀ i j, A j i = A i j)
    {a : ℝ} (hdiag : ∀ i, A i i = a) :
    zReadout (nextMatrix c A) =
      c ^ 2 * (offEnergy A 0 - offEnergy A 1) /
        (2 * (Fintype.card ι : ℝ) * a ^ 2 +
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
  simp only [R, within_retained c A hdiag, cross_retained c A] at h0
  rw [hcross] at h1
  simp only [R, within_retained c A hdiag, cross_retained c A] at h1
  have ht : S.trace =
      2 * (Fintype.card ι : ℝ) * a ^ 2 +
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

/-- The retained cross energy tightens the endpoint bound. For positive cap and
nonzero retention, the signed endpoints distinguish the two saturated sectors. -/
private theorem energy_ratio_endpoints (c D K p q e : ℝ)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hpK : p ≤ K) (hqK : q ≤ K) :
    let z := c ^ 2 * (p - q) / (2 * D + c ^ 2 * (p + q + 2 * e))
    let retained := c ^ 2 * K / (2 * D + c ^ 2 * (K + 2 * e))
    let original := c ^ 2 * K / (2 * D + c ^ 2 * K)
    let baseline := 2 * D + c ^ 2 * (2 * e)
    let first := ((baseline = 0 ∧ 0 < p) ∨ (0 < baseline ∧ p = K)) ∧ q = 0
    let second := p = 0 ∧ ((baseline = 0 ∧ 0 < q) ∨ (0 < baseline ∧ q = K))
    |z| ≤ retained ∧ retained ≤ original ∧
      (retained = original ↔ c = 0 ∨ K = 0 ∨ e = 0) ∧
      (retained < original ↔ c ≠ 0 ∧ 0 < K ∧ e ≠ 0) ∧
      (retained = 0 ↔ c = 0 ∨ K = 0) ∧
      (original = 0 ↔ c = 0 ∨ K = 0) ∧
      (c = 0 ∨ K = 0 → z = 0) ∧
      (c ≠ 0 → 0 < K →
        (|z| = retained ↔ first ∨ second) ∧
        (|z| = original ↔ (first ∨ second) ∧ e = 0) ∧
        (z = retained ↔ first) ∧ (z = -retained ↔ second) ∧
        (baseline = 0 → retained = 1 ∧ original = 1 ∧ z = (p - q) / (p + q))) := by
  dsimp only
  by_cases hc : c = 0
  · simp [hc]
  by_cases hKzero : K = 0
  · have hpzero := le_antisymm (hKzero ▸ hpK) hp
    have hqzero := le_antisymm (hKzero ▸ hqK) hq
    simp [hKzero, hpzero, hqzero]
  let t := c ^ 2
  let base := 2 * D + t * (2 * e)
  let z := t * (p - q) / (base + t * (p + q))
  let retained := t * K / (base + t * K)
  let original := t * K / (2 * D + t * K)
  let a := |p - q|
  have ht : 0 ≤ t := sq_nonneg c
  have htpos : 0 < t := sq_pos_of_ne_zero hc
  have hK : 0 ≤ K := hp.trans hpK
  have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hKzero)
  by_cases hbase_zero : base = 0
  · have hcross : 0 ≤ t * (2 * e) := by positivity
    have hDzero : D = 0 := by dsimp only [base] at hbase_zero; linarith
    have hezero : e = 0 := by
      have hz : t * (2 * e) = 0 := by simpa [base, hDzero] using hbase_zero
      have := (mul_eq_zero.mp hz).resolve_left htpos.ne'
      linarith
    have hnum : c ^ 2 * K ≠ 0 := (mul_pos htpos hKpos).ne'
    have hr : c ^ 2 * K / (2 * D + c ^ 2 * (K + 2 * e)) = 1 := by simp [hDzero, hezero, hnum]
    have hr0 : c ^ 2 * K / (2 * D + c ^ 2 * K) = 1 := by simp [hDzero, hnum]
    have hz : c ^ 2 * (p - q) / (2 * D + c ^ 2 * (p + q + 2 * e)) =
        (p - q) / (p + q) := by
      simpa only [hDzero, hezero, mul_zero, add_zero, zero_add] using
        mul_div_mul_left (p - q) (p + q) (pow_ne_zero 2 hc)
    have habs : |(p - q) / (p + q)| ≤ 1 := by
      by_cases hsum : p + q = 0
      · simp [hsum]
      rw [abs_div, abs_of_nonneg (add_nonneg hp hq),
        div_le_one (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hsum))]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfirst := energy_balance_eq_one p q hp hq
    have hsecond : (p - q) / (p + q) = -1 ↔ p = 0 ∧ 0 < q := by
      rw [← neg_inj, ← neg_div, neg_sub, neg_neg, add_comm p q,
        energy_balance_eq_one q p hq hp, and_comm]
    have heq : |(p - q) / (p + q)| = 1 ↔ (0 < p ∧ q = 0) ∨ (p = 0 ∧ 0 < q) := by
      rw [show (1 : ℝ) = |1| by norm_num, abs_eq_abs, hfirst, hsecond]
    rw [hr, hr0, hz]
    simp [hDzero, hezero, hc, hKzero, hKpos, habs, heq, hfirst, hsecond]
  have hbase_nonneg : 0 ≤ base := by dsimp [base]; positivity
  have hbase : 0 < base := lt_of_le_of_ne hbase_nonneg (Ne.symm hbase_zero)
  have hzdenom : 0 < base + t * (p + q) := by positivity
  have hrdenom : 0 < base + t * K := by positivity
  have hodenom : 0 < 2 * D + t * K := by positivity
  have hmax : a ≤ K := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : a ≤ p + q := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : |z| = t * a / (base + t * (p + q)) := by
    dsimp only [z]
    rw [abs_div, abs_of_pos hzdenom, abs_mul, abs_of_nonneg ht]
  have hgap :
      t*K * (base + t*(p+q)) - t*a * (base + t*K) =
        t*base*(K-a) + t*t*K*(p+q-a) := by ring
  have hb : |z| ≤ retained := by
    rw [habs]
    apply (div_le_div_iff₀ hzdenom hrdenom).mpr
    apply sub_nonneg.mp
    rw [hgap]
    exact add_nonneg (mul_nonneg (mul_nonneg ht hbase.le) (sub_nonneg.mpr hmax))
      (mul_nonneg (mul_nonneg (mul_nonneg ht ht) hK) (sub_nonneg.mpr hsum))
  have hr : retained ≤ original := by
    apply (div_le_div_iff₀ hrdenom hodenom).mpr
    have hdenom : 2 * D + t * K ≤ base + t * K := by
      dsimp only [base]
      have hadd : 0 ≤ t * (2 * e) := by positivity
      linarith only [hadd]
    exact mul_le_mul_of_nonneg_left hdenom (mul_nonneg ht hK)
  have hzident : z = c ^ 2 * (p - q) / (2 * D + c ^ 2 * (p + q + 2 * e)) := by
    dsimp [z, t, base]
    congr 1
    ring
  have hrident : retained = c ^ 2 * K / (2 * D + c ^ 2 * (K + 2 * e)) := by
    dsimp [retained, t, base]
    congr 1
    ring
  rw [← hzident, ← hrident]
  have hbaseline : 2 * D + c ^ 2 * (2 * e) ≠ 0 := hbase_zero
  have hbaseline_pos : 0 < 2 * D + c ^ 2 * (2 * e) := hbase
  simp only [hbaseline, hbaseline_pos, false_and, true_and, false_or,
    false_implies, and_true]
  have hcap_eq : retained = original ↔ e = 0 := by
    constructor
    · intro h
      have heq := (div_eq_div_iff hrdenom.ne' hodenom.ne').mp h
      change t*K * (2*D+t*K) = t*K * (base+t*K) at heq
      have hdenom := mul_left_cancel₀ (mul_pos htpos hKpos).ne' heq
      dsimp [base] at hdenom
      have hz : t * (2 * e) = 0 := by linarith only [hdenom]
      exact (mul_eq_zero.mp hz).resolve_left htpos.ne' |> (fun h => by linarith only [h])
    · intro h
      simp [retained, original, base, h]
  have hcap_lt : retained < original ↔ e ≠ 0 := by
    simp only [lt_iff_le_and_ne, hr, true_and, ne_eq, hcap_eq]
  have hretpos : 0 < retained := div_pos (mul_pos htpos hKpos) hrdenom
  have horigpos : 0 < original := div_pos (mul_pos htpos hKpos) hodenom
  refine ⟨hb, hr, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
  · simpa only [hc, hKzero, false_or] using hcap_eq
  · simpa only [ne_eq, hc, hKpos, not_false_eq_true, true_and] using hcap_lt
  · simp [hretpos.ne', hc, hKzero]
  · change original = 0 ↔ c = 0 ∨ K = 0
    simp only [horigpos.ne', hc, hKzero, or_false]
  · simp [hc, hKzero]
  have hfirst : p = K ∧ q = 0 → z = retained := by
    rintro ⟨rfl, rfl⟩
    simp [z, retained]
  have hsecond : p = 0 ∧ q = K → z = -retained := by
    rintro ⟨rfl, rfl⟩
    simp [z, retained, neg_div]
  have hret_eq : |z| = retained ↔ (p = K ∧ q = 0) ∨ (p = 0 ∧ q = K) := by
    constructor
    · intro h
      rw [habs] at h
      have hn := (div_eq_div_iff hzdenom.ne' hrdenom.ne').mp h
      have hzero : t*base*(K-a) + t*t*K*(p+q-a) = 0 := by
        rw [← hgap, hn, sub_self]
      have hnonneg := mul_nonneg (mul_nonneg (mul_nonneg ht ht) hK) (sub_nonneg.mpr hsum)
      have heq : a = K := by
        by_contra! hne
        have hlt := lt_of_le_of_ne hmax hne
        have hpos := mul_pos (mul_pos htpos hbase) (sub_pos.mpr hlt)
        linarith only [hzero, hpos, hnonneg]
      dsimp [a] at heq
      by_cases hpq : p ≤ q
      · rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at heq
        exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hpq))] at heq
        exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (h|h)
      · rw [hfirst h, abs_of_pos hretpos]
      · rw [hsecond h, abs_neg, abs_of_pos hretpos]
  refine ⟨hret_eq, ?_, ?_, ?_⟩
  · constructor
    · intro h
      change |z| = original at h
      have heq : retained = original := le_antisymm hr (h ▸ hb)
      exact ⟨hret_eq.mp (h.trans heq.symm), hcap_eq.mp heq⟩
    · rintro ⟨hend, he⟩
      exact (hret_eq.mpr hend).trans (hcap_eq.mpr he)
  · refine ⟨fun h => ?_, hfirst⟩
    have ha := hret_eq.mp (by rw [h, abs_of_pos hretpos])
    rcases ha with ha | ha
    · exact ha
    · have hs := hsecond ha
      rw [h] at hs
      linarith only [hs, hretpos]
  · refine ⟨fun h => ?_, hsecond⟩
    have ha := hret_eq.mp (by rw [h, abs_neg, abs_of_pos hretpos])
    rcases ha with ha | ha
    · have hs := hfirst ha
      rw [h] at hs
      linarith only [hs, hretpos]
    · exact ha

private theorem abs_energy_ratio_le (c baseline cap p q e : ℝ)
    (hd : 0 < baseline) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hpmax : p ≤ cap) (hqmax : q ≤ cap) :
    |c ^ 2 * (p - q) / (baseline + c ^ 2 * (p + q + e))| ≤
      c ^ 2 * cap / (baseline + c ^ 2 * cap) := by
  have h := energy_ratio_endpoints c (baseline / 2) cap p q (e / 2)
    (by positivity) hp hq (by positivity) hpmax hqmax
  have hbase : 2 * (baseline / 2) = baseline := by ring
  have hcross : 2 * (e / 2) = e := by ring
  simpa only [hbase, hcross] using h.1.trans h.2.1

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

private theorem offEnergy_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Frame ι) {a : ℝ} (hdiag : ∀ i, A i i = a) (b : Fin 2) :
    offEnergy A b = 0 ↔ sector A b = a • (1 : Matrix ι ι ℝ) := by
  have hnonneg (i : ι) :
      0 ≤ ∑ j ∈ Finset.univ.erase i, A (b,i) (b,j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold offEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    ext i j
    by_cases he : i = j
    · subst j
      simp [sector, hdiag]
    · have hsquare := (Finset.sum_eq_zero_iff_of_nonneg
        (fun (x : ι) _ => sq_nonneg (A (b,i) (b,x)))).mp (h i) j
        (Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩)
      simpa [sector, Matrix.one_apply, he] using (sq_eq_zero_iff.mp hsquare)
  · intro h i
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hentry : A (b,i) (b,j) = 0 := by
      simpa [sector, Matrix.one_apply, hij] using congrFun (congrFun h i) j
    simp [hentry]

private theorem crossEnergy_eq_zero_iff {ι : Type*} [Fintype ι] (A : Frame ι) :
    crossEnergy A = 0 ↔ ∀ i j, A (0, i) (1, j) = 0 := by
  unfold crossEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i j
    have hsquare := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (x : ι) _ => sq_nonneg (A (0,i) (1,x)))).mp (h i) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsquare
  · intro h i
    simp [h i]

/-- The actual upper cross-block energy tightens the absolute Z readout bound.
The radii agree at zero retention, zero cap energy, or a zero cross block.
The first two cases give zero radii and zero readout. At positive radius,
the signed endpoint criterion distinguishes positive and zero baseline energy. -/
theorem actual_cross_energy_endpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : A.IsSymm)
    {a U : ℝ} (hdiag : ∀ i, A i i = a) :
    let slice (b : Fin 2) := A.submatrix (fun i => (b, i)) (fun i => (b, i))
    ∀ (_hcap : ∀ b, (slice b * slice b).trace ≤ U),
    let baseEnergy := (Fintype.card ι : ℝ) * a ^ 2
    let capEnergy := U - baseEnergy
    let cross := ∑ i, ∑ j, A (0, i) (1, j) ^ 2
    let baseline := 2 * baseEnergy + c ^ 2 * (2 * cross)
    let retained := c ^ 2 * capEnergy / (2 * baseEnergy + c ^ 2 * (capEnergy + 2 * cross))
    let original := c ^ 2 * capEnergy / (2 * baseEnergy + c ^ 2 * capEnergy)
    let readout := (∑ i, nextMatrix c A (0, i) (0, i)) - ∑ i, nextMatrix c A (1, i) (1, i)
    let p := (slice 0 * slice 0).trace - baseEnergy
    let q := (slice 1 * slice 1).trace - baseEnergy
    let first := ((baseline = 0 ∧ 0 < p) ∨ (0 < baseline ∧ (slice 0 * slice 0).trace = U)) ∧
      slice 1 = a • (1 : Matrix ι ι ℝ)
    let second := slice 0 = a • (1 : Matrix ι ι ℝ) ∧
      ((baseline = 0 ∧ 0 < q) ∨ (0 < baseline ∧ (slice 1 * slice 1).trace = U))
    |readout| ≤ retained ∧ retained ≤ original ∧
      (retained = original ↔ c = 0 ∨ capEnergy = 0 ∨ (∀ i j, A (0, i) (1, j) = 0)) ∧
      (retained < original ↔ c ≠ 0 ∧ 0 < capEnergy ∧ (∃ i j, A (0, i) (1, j) ≠ 0)) ∧
      (retained = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (original = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (c = 0 ∨ capEnergy = 0 → readout = 0) ∧
      (c ≠ 0 → baseEnergy < U →
        (|readout| = retained ↔ first ∨ second) ∧
        (|readout| = original ↔ (first ∨ second) ∧ (∀ i j, A (0, i) (1, j) = 0)) ∧
        (readout = retained ↔ first) ∧ (readout = -retained ↔ second) ∧
        (baseline = 0 → retained = 1 ∧ original = 1 ∧ readout = (p - q) / (p + q))) := by
  intro slice hcap baseEnergy capEnergy cross baseline
  change ∀ b, (sector A b * sector A b).trace ≤ U at hcap
  have hb : 0 ≤ baseEnergy := by dsimp [baseEnergy]; positivity
  have hs (i j : Fin 2 × ι) : A j i = A i j := hA.apply i j
  have hOff (b : Fin 2) : offEnergy A b ≤ U - baseEnergy := by
    have h := hcap b
    rw [sector_square_trace hs hdiag b] at h
    exact le_sub_iff_add_le'.mpr h
  have hOff_nonneg (b : Fin 2) : 0 ≤ offEnergy A b := by
    unfold offEnergy
    positivity
  have hCross : 0 ≤ crossEnergy A := by unfold crossEnergy; positivity
  have hEnergy (b : Fin 2) : (sector A b * sector A b).trace - baseEnergy = offEnergy A b := by
    rw [sector_square_trace hs hdiag b]
    exact add_sub_cancel_left baseEnergy _
  have hSat (b : Fin 2) : offEnergy A b = U - baseEnergy ↔
      (sector A b * sector A b).trace = U := by
    rw [← hEnergy, sub_left_inj]
  obtain ⟨hbound, hcompare, hcap_eq, hcap_lt, hret_zero, horig_zero, hcenter, heq⟩ :=
    energy_ratio_endpoints c baseEnergy (U - baseEnergy)
      (offEnergy A 0) (offEnergy A 1) (crossEnergy A) hb
      (hOff_nonneg 0) (hOff_nonneg 1) hCross (hOff 0) (hOff 1)
  dsimp only [capEnergy, baseEnergy, cross, baseline]
  rw [show (∑ i, nextMatrix c A (0, i) (0, i)) - (∑ i, nextMatrix c A (1, i) (1, i)) =
      zReadout (nextMatrix c A) from rfl,
    zReadout_nextFrame c hs hdiag, mul_assoc 2 (Fintype.card ι : ℝ) (a ^ 2)]
  have hCrossNe : crossEnergy A ≠ 0 ↔ ∃ i j, A (0, i) (1, j) ≠ 0 := by
    simp only [ne_eq, crossEnergy_eq_zero_iff A, not_forall]
  rw [crossEnergy_eq_zero_iff A] at hcap_eq
  rw [hCrossNe] at hcap_lt
  refine ⟨hbound, hcompare, hcap_eq, hcap_lt, hret_zero, horig_zero, hcenter, fun hc hU => ?_⟩
  have h := heq hc (sub_pos.mpr hU)
  simp only [hSat, offEnergy_eq_zero_iff A hdiag, crossEnergy_eq_zero_iff A] at h
  rw [show (slice 0 * slice 0).trace - (Fintype.card ι : ℝ) * a ^ 2 = offEnergy A 0 from hEnergy 0,
    show (slice 1 * slice 1).trace - (Fintype.card ι : ℝ) * a ^ 2 = offEnergy A 1 from hEnergy 1]
  simpa only [baseEnergy, crossEnergy, sector, slice] using h

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
