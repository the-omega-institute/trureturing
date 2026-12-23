/- GID: D5/S3/Zeros/SeparatedPolynomialRoots
   generality: G
   mirror-B: D5/B/S3/Zeros/SeparatedPolynomialRoots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Root brackets for separated coefficient ratios, simple-root factorizations, and the even complex lift. -/

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic

namespace SeparatedPolynomialSign

open scoped BigOperators Polynomial

/-- A finite geometric tail with decay at least `1 / 512`, including the empty tail. -/
private theorem geometricTail (u : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ t < N, 512 * u (t + 1) ≤ u t) (hterminal : 0 ≤ u N) :
    511 * (∑ t ∈ Finset.range N, u (t + 1)) ≤ u 0 := by
  have telescope (d : ℕ) (hd : d ≤ N) :
      511 * (∑ t ∈ Finset.range d, u (t + 1)) + u d ≤ u 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hnext := hstep d (by omega)
      rw [Finset.sum_range_succ]
      linarith
  linarith [telescope N le_rfl]

/-- On the full scaling interval, the two neighboring terms control the
evaluation up to a signed error of at most `9 / 2044` times the pivot term. -/
private theorem signedEvalEstimate (p : ℝ[X])
    (hc : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < p.natDegree →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2))
    (m : ℕ) (hm : m < p.natDegree)
    (α : ℝ) (hαlo : 3 / 4 ≤ α) (hαhi : α ≤ 5 / 4) :
    let r := p.coeff m / p.coeff (m + 1)
    let b := p.coeff m * (α * r) ^ m
    0 < b ∧
      |(-1 : ℝ) ^ m * p.eval (-(α * r)) - (1 - α) * b| ≤ (9 / 2044) * b := by
  let n := p.natDegree
  let c := p.coeff
  let r (j : ℕ) := c j / c (j + 1)
  change ∀ j, j + 1 < n → 768 * r j ≤ r (j + 1) at hgap
  let x := α * r m
  let b (j : ℕ) := c j * x ^ j
  change 0 < b m ∧
    |(-1 : ℝ) ^ m * p.eval (-x) - (1 - α) * b m| ≤ (9 / 2044) * b m

  have r_pos (j : ℕ) (hj : j < n) : 0 < r j :=
    div_pos (hc j hj.le) (hc (j + 1) (by omega))
  have hx : 0 < x := mul_pos (by linarith) (r_pos m hm)
  have b_pos (j : ℕ) (hj : j ≤ n) : 0 < b j :=
    mul_pos (hc j hj) (pow_pos hx j)
  refine ⟨b_pos m hm.le, ?_⟩

  have r_mono (j k : ℕ) (hjk : j ≤ k) (hk : k < n) : r j ≤ r k := by
    induction k with
    | zero =>
      have : j = 0 := by omega
      subst j
      exact le_rfl
    | succ k ih =>
      by_cases he : j = k + 1
      · subst j
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (by
          have h := hgap k (by omega)
          have hp := r_pos k (by omega)
          linarith)
  have step (j : ℕ) (hj : j < n) : r j * b (j + 1) = x * b j := by
    change (c j / c (j + 1)) * (c (j + 1) * x ^ (j + 1)) = x * (c j * x ^ j)
    rw [← mul_assoc, div_mul_cancel₀ _ (hc (j + 1) (by omega)).ne', pow_succ]
    ring
  have hcentral : b (m + 1) = α * b m := by
    apply mul_left_cancel₀ (r_pos m hm).ne'
    calc
      r m * b (m + 1) = x * b m := step m hm
      _ = r m * (α * b m) := by dsimp [x]; ring
  have hleft (j : ℕ) (hj : j < m) : 512 * b j ≤ b (j + 1) := by
    have hgap' := (hgap j (by omega)).trans (r_mono (j + 1) m (by omega) hm)
    have hrx : 512 * r j ≤ x := by
      have hscale := mul_le_mul_of_nonneg_right hαlo (r_pos m hm).le
      change (3 / 4 : ℝ) * r m ≤ x at hscale
      linarith
    apply le_of_mul_le_mul_left _ (r_pos j (by omega))
    calc
      r j * (512 * b j) = (512 * r j) * b j := by ring
      _ ≤ x * b j := mul_le_mul_of_nonneg_right hrx (b_pos j (by omega)).le
      _ = r j * b (j + 1) := (step j (by omega)).symm
  have hright (j : ℕ) (hmj : m + 1 ≤ j) (hj : j < n) : 512 * b (j + 1) ≤ b j := by
    have hgap' := (hgap m (by omega)).trans (r_mono (m + 1) j hmj hj)
    have hxr : 512 * x ≤ r j := by
      have hscale := mul_le_mul_of_nonneg_right hαhi (r_pos m hm).le
      change x ≤ (5 / 4 : ℝ) * r m at hscale
      have hp := r_pos m hm
      linarith
    apply le_of_mul_le_mul_left _ hx
    calc
      x * (512 * b (j + 1)) = (512 * x) * b (j + 1) := by ring
      _ ≤ r j * b (j + 1) := mul_le_mul_of_nonneg_right hxr (b_pos (j + 1) (by omega)).le
      _ = x * b j := step j hj

  let N := n - (m + 1)
  have hleftSum : 511 * (∑ t ∈ Finset.range m, b (m - 1 - t)) ≤ b m := by
    have h := geometricTail (fun t => b (m - t)) m (by
      intro t ht
      have he : m - 1 - t + 1 = m - t := by omega
      have hs := hleft (m - 1 - t) (by omega)
      rw [he] at hs
      simpa only [Nat.sub_sub, Nat.add_comm] using hs) (by simpa using (b_pos 0 (Nat.zero_le n)).le)
    simpa only [Nat.sub_zero, Nat.sub_sub, Nat.add_comm] using h
  have hrightSum : 511 * (∑ t ∈ Finset.range N, b (m + 2 + t)) ≤ b (m + 1) := by
    have h := geometricTail (fun t => b (m + 1 + t)) N (by
      intro t ht
      rw [← Nat.add_assoc]
      exact hright (m + 1 + t) (by omega) (by dsimp [N] at ht; omega)) (by
      have he : m + 1 + N = n := by dsimp [N]; omega
      rw [he]
      exact (b_pos n le_rfl).le)
    simpa only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm (m + 1) _ 1] using h

  let F (j : ℕ) := c j * (-x) ^ j
  let L := ∑ t ∈ Finset.range m, F (m - 1 - t)
  let R := ∑ t ∈ Finset.range N, F (m + 2 + t)
  have heval : p.eval (-x) = L + F m + F (m + 1) + R := by
    rw [Polynomial.eval_eq_sum_range]
    change ∑ j ∈ Finset.range (n + 1), F j = _
    have hn : n + 1 = (m + 2) + N := by dsimp [N]; omega
    rw [hn, Finset.sum_range_add F, Finset.sum_range_succ, Finset.sum_range_succ,
      ← Finset.sum_range_reflect F m]
  have abs_F (j : ℕ) (hj : j ≤ n) : |F j| = b j := by
    change |c j * (-x) ^ j| = c j * x ^ j
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hx, abs_of_pos (hc j hj)]
  have habsL : |L| ≤ ∑ t ∈ Finset.range m, b (m - 1 - t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro t ht
    exact abs_F _ (by omega)
  have habsR : |R| ≤ ∑ t ∈ Finset.range N, b (m + 2 + t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro t ht
    have ht' := Finset.mem_range.mp ht
    dsimp [N] at ht'
    exact abs_F _ (by omega)
  have htail : 511 * |L + R| ≤ b m + b (m + 1) := by
    linarith [abs_add_le L R]
  have herror : |L + R| ≤ (9 / 2044) * b m := by
    rw [hcentral] at htail
    have hscale := mul_le_mul_of_nonneg_right hαhi (b_pos m hm.le).le
    linarith

  let s := (-1 : ℝ) ^ m
  have abs_s : |s| = 1 := by simp [s, abs_pow]
  have square_s : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    norm_num
  have signed_F (j : ℕ) : F j = (-1 : ℝ) ^ j * b j := by
    change c j * (-x) ^ j = (-1 : ℝ) ^ j * (c j * x ^ j)
    rw [← neg_one_mul x, mul_pow]
    ring
  have hpair : s * (F m + F (m + 1)) = (1 - α) * b m := by
    rw [signed_F m, signed_F (m + 1), pow_succ, hcentral]
    change s * (s * b m + s * (-1) * (α * b m)) = _
    calc
      _ = (s * s) * ((1 - α) * b m) := by ring
      _ = _ := by rw [square_s, one_mul]
  change |s * p.eval (-x) - (1 - α) * b m| ≤ _
  rw [heval, ← hpair]
  have he : s * (L + F m + F (m + 1) + R) - s * (F m + F (m + 1)) =
      s * (L + R) := by ring
  rw [he, abs_mul, abs_s, one_mul]
  exact herror

/-- Positive coefficients with successively separated ratios bracket a root
around the negative of every coefficient ratio. -/
theorem exists_root_Ioo (p : ℝ[X])
    (hc : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < p.natDegree →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2))
    (m : ℕ) (hm : m < p.natDegree) :
    let r := p.coeff m / p.coeff (m + 1)
    ∃ z ∈ Set.Ioo (-(5 / 4 : ℝ) * r) (-(3 / 4 : ℝ) * r), p.eval z = 0 := by
  let r := p.coeff m / p.coeff (m + 1)
  let a := -(5 / 4 : ℝ) * r
  let b := -(3 / 4 : ℝ) * r
  let s := (-1 : ℝ) ^ m
  let f (z : ℝ) := s * p.eval z
  change ∃ z ∈ Set.Ioo a b, p.eval z = 0
  have hr : 0 < r := div_pos (hc m hm.le) (hc (m + 1) (by omega))
  have hab : a < b := mul_lt_mul_of_pos_right (by norm_num) hr
  have estimate (α : ℝ) (hlo : 3 / 4 ≤ α) (hhi : α ≤ 5 / 4) :
      let B := p.coeff m * (α * r) ^ m
      |f (-α * r) - (1 - α) * B| < (1 / 4) * B := by
    obtain ⟨hB, hbound⟩ := signedEvalEstimate p hc hgap m hm α hlo hhi
    rw [neg_mul]
    exact hbound.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hB)
  have ha : f a < 0 := by
    have h := (abs_lt.mp (estimate (5 / 4) (by norm_num) le_rfl)).2
    change f a - (1 - (5 / 4 : ℝ)) * (p.coeff m * ((5 / 4 : ℝ) * r) ^ m) <
      (1 / 4 : ℝ) * (p.coeff m * ((5 / 4 : ℝ) * r) ^ m) at h
    linarith
  have hb : 0 < f b := by
    have h := (abs_lt.mp (estimate (3 / 4) le_rfl (by norm_num))).1
    change -((1 / 4 : ℝ) * (p.coeff m * ((3 / 4 : ℝ) * r) ^ m)) <
      f b - (1 - (3 / 4 : ℝ)) * (p.coeff m * ((3 / 4 : ℝ) * r) ^ m) at h
    linarith
  have hf : ContinuousOn f (Set.Icc a b) := continuousOn_const.mul p.continuousOn
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hab.le hf
    (show 0 ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  refine ⟨z, ⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩, ?_⟩
  · intro he
    exact ha.ne (he ▸ hzero)
  · intro he
    exact hb.ne' (he ▸ hzero)
  · exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num [s]))

end SeparatedPolynomialSign

namespace SeparatedPolynomialFactorization

open scoped BigOperators Polynomial
open Polynomial

private theorem factorization_of_distinct_roots {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] (p : R[X]) (hp : p.Monic) (hdeg : p.natDegree = Fintype.card ι)
    (z : ι → R) (hinj : Function.Injective z) (hzero : ∀ i, p.IsRoot (z i)) :
    p = (∏ i, (X - C (z i))) ∧ p.roots.card = Fintype.card ι ∧ p.roots.Nodup := by
  classical
  let S := Finset.univ.image z
  have hScard : S.card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hp.ne_zero).mpr (hzero i)
  have hcard_le : p.roots.card ≤ S.val.card := by
    simpa [hdeg, hScard] using card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle hcard_le
  have hcard : p.roots.card = Fintype.card ι := by
    rw [← heq]
    exact hScard
  refine ⟨?_, hcard, heq ▸ S.nodup⟩
  calc
    p = (p.roots.map fun x => X - C x).prod :=
      (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hdeg.symm)).symm
    _ = ∏ x ∈ S, (X - C x) := by rw [← heq]; rfl
    _ = ∏ i, (X - C (z i)) := Finset.prod_image hinj.injOn

/-- One root in each of `k` disjoint sets exhausts the roots of a monic
polynomial of degree `k`, with every root occurring once. -/
theorem exists_factorization_of_disjoint {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k)
    (s : Fin k → Set ℝ) (hdisjoint : Pairwise fun i j => Disjoint (s i) (s j))
    (hroot : ∀ i, ∃ z ∈ s i, p.IsRoot z) :
    ∃ z : Fin k → ℝ, (∀ i, z i ∈ s i) ∧ Function.Injective z ∧
      p = (∏ i, (X - C (z i))) ∧ p.roots.card = k ∧ p.roots.Nodup := by
  classical
  choose z hz hzero using hroot
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisjoint hne) (hz i) (hij.symm ▸ hz j)
  refine ⟨z, hz, hinj, ?_⟩
  simpa only [Fintype.card_fin] using
    factorization_of_distinct_roots p hp (by simpa only [Fintype.card_fin] using hdeg)
      z hinj hzero

/-- Strict endpoint sign changes in disjoint intervals give all linear
factors, with one simple root in each interval. -/
theorem exists_factorization_of_sign_intervals {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k) (a b : Fin k → ℝ)
    (hab : ∀ i, a i < b i)
    (hdisjoint : Pairwise fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hsign : ∀ i, p.eval (a i) * p.eval (b i) < 0) :
    ∃ z : Fin k → ℝ, (∀ i, z i ∈ Set.Ioo (a i) (b i)) ∧ Function.Injective z ∧
      p = (∏ i, (X - C (z i))) ∧ p.roots.card = k ∧ p.roots.Nodup := by
  refine exists_factorization_of_disjoint p hp hdeg (fun i => Set.Ioo (a i) (b i))
    hdisjoint ?_
  intro i
  rcases mul_neg_iff.mp (hsign i) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' (hab i).le p.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Ioo (hab i).le p.continuousOn ⟨ha, hb⟩

/-- Adjacent positive coefficient ratios separated by a factor of at least
`768` yield a real linear factor in every strict ratio bracket. -/
theorem exists_factorization_of_ratio_gap {k : ℕ} (p : ℝ[X])
    (hp : p.Monic) (hdeg : p.natDegree = k)
    (hc : ∀ j ≤ k, 0 < p.coeff j)
    (hgap : ∀ j, j + 1 < k →
      768 * (p.coeff j / p.coeff (j + 1)) ≤ p.coeff (j + 1) / p.coeff (j + 2)) :
    let r (i : Fin k) := p.coeff i / p.coeff (i.val + 1)
    ∃ ρ : Fin k → ℝ, (∀ i, (3 / 4 : ℝ) * r i < ρ i ∧ ρ i < (5 / 4 : ℝ) * r i) ∧
      Function.Injective ρ ∧ p = (∏ i, (X + C (ρ i))) ∧ p.roots.card = k ∧
      p.roots.Nodup := by
  let r (i : Fin k) := p.coeff i / p.coeff (i.val + 1)
  let s (i : Fin k) := Set.Ioo (-(5 / 4 : ℝ) * r i) (-(3 / 4 : ℝ) * r i)
  have hpos (i : Fin k) : 0 < r i :=
    div_pos (hc i i.isLt.le) (hc (i.val + 1) i.isLt)
  have hmono : Monotone r := by
    cases k with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hstep : 768 * r i.castSucc ≤ r i.succ := hgap i (Nat.succ_lt_succ i.isLt)
      linarith [hpos i.castSucc]
  have hordered {i j : Fin k} (hij : i < j) : Disjoint (s i) (s j) := by
    have hij' : i.val + 1 ≤ j.val := hij
    let iNext : Fin k := ⟨i.val + 1, hij'.trans_lt j.isLt⟩
    have hstep : 768 * r i ≤ r iNext := hgap i iNext.isLt
    have hscale : 768 * r i ≤ r j := hstep.trans (hmono (show iNext ≤ j from hij'))
    have hsep : -(3 / 4 : ℝ) * r j ≤ -(5 / 4 : ℝ) * r i := by
      linarith [hpos i]
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (hy.2.trans_le hsep).not_gt hx.1
  have hdisjoint : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered h
    · exact (hordered h).symm
  have hroot (i : Fin k) : ∃ z ∈ s i, p.IsRoot z := by
    exact SeparatedPolynomialSign.exists_root_Ioo p (by simpa only [hdeg] using hc)
      (by simpa only [hdeg] using hgap) i (hdeg ▸ i.isLt)
  obtain ⟨z, hz, hinj, hprod, hcard, hnodup⟩ :=
    exists_factorization_of_disjoint p hp hdeg s hdisjoint hroot
  refine ⟨fun i => -z i, ?_, neg_injective.comp hinj, ?_, hcard, hnodup⟩
  · intro i
    have hlo := (hz i).1
    have hhi := (hz i).2
    change -(5 / 4 : ℝ) * r i < z i at hlo
    change z i < -(3 / 4 : ℝ) * r i at hhi
    change (3 / 4 : ℝ) * r i < -z i ∧ -z i < (5 / 4 : ℝ) * r i
    exact ⟨by linarith, by linarith⟩
  · simpa only [C_neg, sub_eq_add_neg] using hprod

/-- The factorization lifts to the even complex polynomial. Each positive
radius contributes the two simple roots `± I * √(ρ i)`. -/
theorem even_lift_factorization {k : ℕ} (p : ℝ[X]) (hp : p.Monic) (hdeg : p.natDegree = k)
    (ρ : Fin k → ℝ) (hpos : ∀ i, 0 < ρ i) (hinj : Function.Injective ρ)
    (hprod : p = ∏ i, (X + C (ρ i))) :
    let E := (p.map Complex.ofRealHom).comp (X ^ 2)
    let z (m : Fin k × Bool) :=
      if m.2 then Complex.I * (Real.sqrt (ρ m.1) : ℂ) else
        -(Complex.I * (Real.sqrt (ρ m.1) : ℂ))
    E = (∏ i, (X ^ 2 + C (ρ i : ℂ))) ∧
      E = (∏ m, (X - C (z m))) ∧ E.roots.card = 2 * k ∧ E.roots.Nodup := by
  let E := (p.map Complex.ofRealHom).comp (X ^ 2)
  let z (m : Fin k × Bool) :=
    if m.2 then Complex.I * (Real.sqrt (ρ m.1) : ℂ) else
      -(Complex.I * (Real.sqrt (ρ m.1) : ℂ))
  have hquadratic : E = ∏ i, (X ^ 2 + C (ρ i : ℂ)) := by
    simp only [E, hprod, Polynomial.map_prod, Polynomial.prod_comp, Polynomial.map_add,
      map_X, map_C, Complex.ofRealHom_eq_coe, add_comp, X_comp, C_comp]
  have hsq (m : Fin k × Bool) : z m ^ 2 = -(ρ m.1 : ℂ) := by
    have hcast : (Real.sqrt (ρ m.1) : ℂ) ^ 2 = (ρ m.1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos m.1).le]
    rcases m with ⟨i, b⟩
    cases b <;> simp [z, mul_pow, Complex.I_sq, hcast]
  have hz_inj : Function.Injective z := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    have hs := congrArg (fun w : ℂ => w ^ 2) hab
    change z (i, a) ^ 2 = z (j, b) ^ 2 at hs
    rw [hsq, hsq] at hs
    have hij : i = j := hinj (Complex.ofReal_injective (neg_injective hs))
    subst j
    have hsqrt := Real.sqrt_pos.mpr (hpos i)
    have him := congrArg Complex.im hab
    cases a <;> cases b <;> simp [z] at him ⊢ <;> linarith
  have hzero (m : Fin k × Bool) : E.IsRoot (z m) := by
    rw [hquadratic, Polynomial.isRoot_prod]
    refine ⟨m.1, Finset.mem_univ _, ?_⟩
    simp [Polynomial.IsRoot, hsq]
  have hmonic : E.Monic := by
    unfold E Monic
    rw [leadingCoeff_comp (by simp), (hp.map _).leadingCoeff,
      (monic_X_pow _).leadingCoeff, one_pow, mul_one]
  have hdegE : E.natDegree = Fintype.card (Fin k × Bool) := by
    simp [E, natDegree_comp, hp.natDegree_map, hdeg, Fintype.card_prod]
  refine ⟨hquadratic, ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm k 2] using
    factorization_of_distinct_roots E hmonic hdegE z hz_inj hzero

end SeparatedPolynomialFactorization
