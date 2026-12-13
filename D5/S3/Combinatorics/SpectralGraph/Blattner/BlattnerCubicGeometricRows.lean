/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicGeometricRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicGeometricRows
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Geometric Rows for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedFold
import Mathlib.RingTheory.Ideal.Quotient.Basic

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def cutoffIdeal (L : ℕ) : Ideal Series := Ideal.span {T ^ L}

abbrev Trunc (L : ℕ) := Series ⧸ cutoffIdeal L

noncomputable abbrev trunc (L : ℕ) : Series →+* Trunc L := Ideal.Quotient.mk _
noncomputable abbrev t (L : ℕ) : Trunc L := trunc L T
noncomputable abbrev E (L n : ℕ) : Trunc L := 1 + t L ^ n
noncomputable abbrev U (L : ℕ) : Trunc L := trunc L V
noncomputable abbrev C₂ (L : ℕ) : F →+* Trunc L := (trunc L).comp PowerSeries.C
noncomputable abbrev trSub (L : ℕ) : F[X] →+* Trunc L := (trunc L).comp subst

theorem trunc_pow_zero (L j : ℕ) (hj : L ≤ j) : t L ^ j = 0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hj)

theorem trunc_eq_coeff {L : ℕ} {A B : Series} (h : trunc L A = trunc L B)
    (u : ℕ) (hu : u < L) : PowerSeries.coeff u A = PowerSeries.coeff u B := by
  have hmem := Ideal.Quotient.eq.mp h
  obtain ⟨S, hS⟩ := Ideal.mem_span_singleton.mp hmem
  have hc := congrArg (PowerSeries.coeff u) hS
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at hc
  exact sub_eq_zero.mp hc

theorem E_large (L j : ℕ) (hj : L ≤ j) : E L j = 1 := by
  rw [show E L j = 1 + t L ^ j from rfl, trunc_pow_zero _ _ hj, add_zero]

theorem trunc_pu (L : ℕ) : E L 1 * U L = 1 := by
  have H := congrArg (trunc L) P_V
  simpa only [E, pow_one, map_mul, map_add, map_one] using H

theorem trunc_two (L : ℕ) : (2 : Trunc L) = 0 := by
  rw [← map_ofNat (C₂ L), show (2 : F) = 0 by decide, map_zero]

theorem unsigned_trSub (L n : ℕ) :
    E L 1 ^ (n + 1) * trSub L (unsigned n) = E L (n + 1) := by
  have h := congrArg (trunc L) (unsigned_subst n)
  simpa only [E, map_mul, map_add, map_one, map_pow, pow_one, RingHom.comp_apply] using h

theorem trSub_X (L : ℕ) : trSub L X = t L * U L ^ 2 := by
  change (trunc L) (subst X) = _
  rw [subst_X, map_mul, map_pow]

theorem trSub_C (L : ℕ) (v : F) : trSub L (C v) = C₂ L v := by
  change (trunc L) (subst (C v)) = _
  rw [subst_C]
  rfl

theorem scale_single (L m i : ℕ) (hi : 1 ≤ i) (hm : i < m) :
    E L 1 ^ (m + 3) * trSub L (singleDeletion m (i - 1)) =
      t L * E L 1 * E L i * E L (m-i) := by
  let j := m - (i-1) - 2
  have h₁ : i-1+1=i := by omega
  have h₂ : j+1=m-i := by dsimp [j]; omega
  have H₁ := unsigned_trSub L (i-1)
  have H₂ := unsigned_trSub L j
  rw [h₁] at H₁
  rw [h₂] at H₂
  have hpow : m+3=1+2+i+(m-i) := by omega
  have hunit : E L 1 ^ 2 * U L ^ 2 = 1 := by rw [← mul_pow, trunc_pu, one_pow]
  unfold singleDeletion
  change E L 1 ^ (m+3) * trSub L (X * unsigned (i-1) * unsigned j) = _
  rw [map_mul, map_mul, trSub_X, hpow]
  simp only [pow_add, pow_one]
  calc
    _ = t L * E L 1 * (E L 1 ^ 2 * U L ^ 2) *
        (E L 1 ^ i * trSub L (unsigned (i-1))) *
        (E L 1 ^ (m-i) * trSub L (unsigned j)) := by ring
    _ = _ := by rw [hunit, mul_one, H₁, H₂]

theorem scale_double_ordered (L m i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m) :
    E L 1 ^ (m+3) * trSub L (doubleDeletion m (i-1) (j-1)) =
      t L ^ 2 * (E L i * E L (j-i-1) * E L (m-j)) := by
  by_cases hnear : j = i+1
  · have hzero : E L (j-i-1) = 0 := by
      rw [show j-i-1=0 by omega, show E L 0 = 1 + t L ^ 0 from rfl, pow_zero]
      exact (one_add_one_eq_two (R := Trunc L)).trans (trunc_two L)
    simp [doubleDeletion, show ¬ (i - 1 + 1 < j - 1) by omega,
      show ¬ (j - 1 + 1 < i - 1) by omega, hzero]
  have hsep : i-1+1<j-1 := by omega
  rw [doubleDeletion, ite_eq_left hsep]
  let v := j-1-(i-1)-2
  let w := m-(j-1)-2
  have Hv := unsigned_trSub L v
  have Hw := unsigned_trSub L w
  have Hi := unsigned_trSub L (i-1)
  rw [show i-1+1=i by omega] at Hi
  rw [show v+1=j-i-1 by dsimp [v]; omega] at Hv
  rw [show w+1=m-j by dsimp [w]; omega] at Hw
  have hunit : E L 1 ^ 4 * (U L ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2*2=4 by decide, ← mul_pow, trunc_pu, one_pow]
  unfold pairDeletion
  change E L 1 ^ (m+3) * trSub L (X^2 * unsigned (i-1) * unsigned v * unsigned w) = _
  rw [map_mul, map_mul, map_mul, map_pow, trSub_X, mul_pow,
    show m+3=4+i+(j-i-1)+(m-j) by omega]
  simp only [pow_add]
  calc
    _ = t L ^ 2 * (E L 1 ^ 4 * (U L ^ 2) ^ 2) *
        ((E L 1 ^ i * trSub L (unsigned (i-1))) *
          (E L 1 ^ (j-i-1) * trSub L (unsigned v)) *
          (E L 1 ^ (m-j) * trSub L (unsigned w))) := by ring
    _ = _ := by rw [hunit, mul_one, Hi, Hv, Hw]

theorem doubleDeletion_symm {R : Type*} [CommRing R] (m i j : ℕ) :
    (doubleDeletion m i j : R[X]) = doubleDeletion m j i := by
  unfold doubleDeletion
  split_ifs <;> first | rfl | omega

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def scaledPair (L m i j : ℕ) : Trunc L :=
  E L 1 ^ (m+3) * trSub L (doubleDeletion m (i-1) (j-1))

theorem scaledPair_self (L m i : ℕ) : scaledPair L m i i = 0 := by
  have hex : ¬ (i - 1 + 1 < i - 1) := by omega
  simp [scaledPair, doubleDeletion, hex]

theorem scaledPair_symm (L m i j : ℕ) : scaledPair L m i j = scaledPair L m j i := by
  unfold scaledPair
  rw [doubleDeletion_symm]

private theorem pair_sums {A : Type*} [AddCommMonoid A] (f : ℕ → A) (h : ℕ) :
    ∑ j ∈ Finset.range (2*h), f (j+1) =
      ∑ j ∈ Finset.range h, (f (j+1) + f (2*h-j)) := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (h+j+1)) h]
  exact Finset.sum_congr rfl fun j hj => by
    have hj' := Finset.mem_range.mp hj
    rw [show h+(h-1-j)+1 = h+h-j by omega]

/-- The geometric part of the deletion sum on the lower side of paper edge i. -/
noncomputable def weightedPrefix (L : ℕ) (κ : ℕ → F) (i : ℕ) : Trunc L :=
  ∑ j ∈ Finset.range (i-1), C₂ L (κ (j+1)) * (E L (j+1) * E L (i-2-j))

theorem scaled_weighted_split (L m i : ℕ) (κ : ℕ → F)
    (hi : 1 ≤ i) (him : i < m)
    (hκ : ∀ j, 1 ≤ j → j < m → κ (m-j) = κ j) :
    ∑ j ∈ Finset.range (m-1), C₂ L (κ (j+1)) * scaledPair L m i (j+1) =
      t L ^ 2 * (E L (m-i) * weightedPrefix L κ i +
        E L i * weightedPrefix L κ (m-i)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (show i-1 ≤ m-1 by omega),
    ← Finset.sum_Ico_consecutive _ (show i-1 ≤ i by omega) (show i ≤ m-1 by omega),
    show Finset.Ico (i-1) i = {i-1} by ext j; simp; omega, Finset.sum_singleton]
  have hself : scaledPair L m i ((i-1)+1) = 0 := by
    rw [show (i-1)+1=i by omega, scaledPair_self]
  rw [hself, mul_zero, zero_add]
  have hleft :
      ∑ j ∈ Finset.range (i-1), C₂ L (κ (j+1)) * scaledPair L m i (j+1) =
        t L^2 * (E L (m-i) * weightedPrefix L κ i) := by
    rw [weightedPrefix, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [scaledPair_symm, scaledPair, scale_double_ordered _ _ _ _ (by omega) (by omega) him,
      show i-(j+1)-1=i-2-j by omega]
    ring
  rw [hleft, mul_add]
  congr 1
  rw [weightedPrefix, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_bij (fun j _ => m-2-j)
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj k hk he
    rw [Finset.mem_Ico] at hj hk
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨m-2-k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have h₁ : m-2-j+1=m-(j+1) := by omega
    have h₂ : m-i-2-(m-2-j)=j+1-i-1 := by omega
    rw [h₁, h₂, hκ (j+1) (by omega) (by omega), scaledPair,
      scale_double_ordered _ _ _ _ hi (by omega) (by omega)]
    ring

set_option maxHeartbeats 2000000 in
/-- Isolate the central complement and the single mirrored two-edge deletion
in the transformed flip column. -/
theorem scaled_column (L i : ℕ) (a b c : Bool) (hi : 1 ≤ i) (hL : i < L-1)
    (hperiod : L % 4 = 0) :
    let m := 2*L-1
    let h := L-1
    let k := labelMismatch h a b c
    let κ : ℕ → F := fun j => bit (period a b c j)
    let D := scaledPair L m i
    E L 1 ^ (m+3) * trSub L (flipColumn h k (i-1)) =
      (1 + C₂ L (κ i)) * (t L * E L 1 * E L i * E L (m-i)) +
      D (m-i) + D h + D L +
      ∑ j ∈ Finset.range (m-1), C₂ L (κ (j+1)) * D (j+1) := by
  dsimp only
  let m := 2*L-1
  let h := L-1
  let k := labelMismatch h a b c
  let κ : ℕ → F := fun j => bit (period a b c j)
  let D := scaledPair L m i
  change E L 1 ^ (m+3) * trSub L (flipColumn h k (i-1)) = _
  have hlen : 2*h+1=m := by dsimp [h,m]; omega
  have hm (j : ℕ) (hj : j<h) : mirror h j = m-(j+1)-1 := by
    dsimp [m]; unfold mirror; omega
  have hi' : i-1<h := by omega
  have hki : (bit (k (i-1)) : F) = κ i := by
    dsimp [k,κ]
    rw [labelMismatch_period, show i-1+1=i by omega, ite_eq_right (by omega), add_zero]
  have hcenter : m-h=L := by dsimp [m,h]; omega
  have ht : m-1=2*h := by dsimp [m,h]; omega
  unfold flipColumn
  rw [hlen, hm _ hi', hki]
  conv_lhs => simp only [map_add, map_sum, map_mul, trSub_C, Finset.mul_sum, mul_add]
  have hsing := scale_single L m i hi (by dsimp [m]; omega)
  have hs : E L 1 ^ (m+3) * trSub L (doubleDeletion m (i-1) (m-i-1)) = D (m-i) := rfl
  have hterm (j : ℕ) (hj : j<h) :
      E L 1 ^ (m+3) *
        (C₂ L (bit (k j)) * (trSub L (doubleDeletion m (i-1) j) +
          trSub L (doubleDeletion m (i-1) (mirror h j)))) =
      (C₂ L (κ (j+1)) + if j+1=h then 1 else 0) * (D (j+1) + D (m-(j+1))) := by
    rw [hm j hj]
    have hk : (bit (k j) : F) = κ (j+1) + (if j+1=h then 1 else 0) :=
      labelMismatch_period h a b c j
    rw [hk, map_add]
    have hc : C₂ L (if j+1=h then (1 : F) else 0) = if j+1=h then 1 else 0 := by split_ifs <;> simp
    rw [hc]
    simp only [D, scaledPair, Nat.add_sub_cancel]
    ring
  have hsum : (∑ j ∈ (Finset.range h).erase (i-1),
      (E L 1 ^ (m+3) * (C₂ L (bit (k j)) * trSub L (doubleDeletion m (i-1) j)) +
       E L 1 ^ (m+3) * (C₂ L (bit (k j)) * trSub L (doubleDeletion m (i-1) (mirror h j))))) =
      ∑ j ∈ (Finset.range h).erase (i-1),
        (C₂ L (κ (j+1)) + if j+1=h then 1 else 0) * (D (j+1) + D (m-(j+1))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simpa only [mul_add] using hterm j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
  rw [hsum, show i-1+1=i by omega]
  have period_reflection (j : ℕ) (hj : j ≤ m) : κ (m-j) = κ j := by
    have hm₈ : m%8=7 := by dsimp [m]; omega
    have hres : (m-j)%8 = 7-j%8 := by omega
    have cert : ∀ (a b c : Bool) (r : Fin 8),
      period a b c (7-r.val) = period a b c r := by decide
    dsimp only [κ]
    rw [← period_mod a b c (m-j), ← period_mod a b c j, hres,
      cert a b c ⟨j%8, Nat.mod_lt _ (by decide)⟩]
  let f : ℕ → Trunc L := fun j =>
    (C₂ L (κ (j+1)) + if j+1=h then 1 else 0) * (D (j+1) + D (m-(j+1)))
  have herase :
      ∑ j ∈ (Finset.range h).erase (i-1), f j = (∑ j ∈ Finset.range h, f j) - f (i-1) :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi'))
  change E L 1 ^ (m+3) * ((C₂ L 1 + C₂ L (κ i)) *
      trSub L (singleDeletion m (i-1))) +
    E L 1 ^ (m+3) * ((C₂ L 1 + C₂ L (κ i)) * trSub L (doubleDeletion m (i-1) (m-i-1))) +
    (∑ j ∈ (Finset.range h).erase (i-1), f j) = _
  rw [map_one, herase]
  have hmove (x y z : Trunc L) : x * (y * z) = y * (x * z) := mul_left_comm _ _ _
  rw [hmove (E L 1 ^ (m+3)) _ (trSub L (singleDeletion m (i-1))), hsing,
    hmove (E L 1 ^ (m+3)) _ (trSub L (doubleDeletion m (i-1) (m-i-1))), hs]
  have hf : f (i-1) = C₂ L (κ i) * D (m-i) := by
    dsimp only [f]
    rw [show i-1+1=i by omega, ite_eq_right (by omega), add_zero,
      show D i = 0 from scaledPair_self L m i, zero_add]
  rw [hf]
  have hfull :
      ∑ j ∈ Finset.range h, f j =
        (∑ j ∈ Finset.range (m-1), C₂ L (κ (j+1)) * D (j+1)) + (D h + D L) := by
    rw [ht, pair_sums (fun j => C₂ L (κ j) * D j) h]
    change (∑ j ∈ Finset.range h,
      (C₂ L (κ (j+1)) + if j+1=h then 1 else 0) * (D (j+1)+D (m-(j+1)))) =
      (∑ j ∈ Finset.range h, (C₂ L (κ (j+1)) * D (j+1) + C₂ L (κ (2*h-j)) * D (2*h-j))) +
      (D h+D L)
    conv_lhs => simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [mul_add, show 2*h-j=m-(j+1) by omega, period_reflection _ (by omega)]
    · rw [Finset.sum_eq_single_of_mem (h-1) (Finset.mem_range.mpr (by omega))]
      · rw [show h-1+1=h by omega, ite_eq_left rfl, one_mul, hcenter]
      · intro j hj hne
        simp [show j+1 ≠ h by omega]
  rw [hfull]
  ring

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def seriesFrom (κ : ℕ → F) (i : ℕ) : Series :=
  PowerSeries.mk fun u => κ (i+u)

@[simp] theorem coeff_seriesFrom (κ : ℕ → F) (i u : ℕ) :
    PowerSeries.coeff u (seriesFrom κ i) = κ (i+u) := PowerSeries.coeff_mk _ _

noncomputable abbrev G (L : ℕ) (κ : ℕ → F) (i : ℕ) : Trunc L :=
  trunc L (seriesFrom κ i)

theorem seriesFrom_step (κ : ℕ → F) (i : ℕ) :
    seriesFrom κ i = PowerSeries.C (κ i) + T * seriesFrom κ (i+1) := by
  ext u
  rw [map_add, PowerSeries.coeff_C, ← pow_one T, PowerSeries.coeff_X_pow_mul']
  simp only [coeff_seriesFrom]
  cases u with
  | zero => simp
  | succ u =>
    simp [show 1 ≤ u+1 by omega, Nat.add_assoc, Nat.add_comm 1]

private theorem finite_forward (κ : ℕ → F) (i : ℕ) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.range (i-1), PowerSeries.C (κ (j+1)) * T^(j+1)) =
      seriesFrom κ 0 + PowerSeries.C (κ 0) + T^i * seriesFrom κ i := by
  ext u
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, map_add,
    coeff_seriesFrom, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul', Nat.zero_add]
  by_cases hm : 0 < u ∧ u < i
  · rw [Finset.sum_eq_single_of_mem (u-1) (Finset.mem_range.mpr (by omega))]
    · simp [show u-1+1=u by omega, show u≠0 by omega, show ¬ i ≤ u by omega]
    · intro j _ hj
      simp [show u ≠ j+1 by omega]
  · rw [Finset.sum_eq_zero (fun j hj => by
      have := Finset.mem_range.mp hj
      simp [show u ≠ j+1 by omega])]
    by_cases hu : u=0
    · subst u
      simp [show ¬ i ≤ 0 by omega, add_self_binary]
    · have hui : i ≤ u := by omega
      simp [hu, hui, show i+(u-i)=u by omega, add_self_binary]

private theorem finite_reverse (κ : ℕ → F) (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m)
    (hm : ∀ j ≤ m, κ (m-j) = κ j) :
    (∑ j ∈ Finset.range (i-1), PowerSeries.C (κ (j+1)) * T^(i-2-j)) =
      seriesFrom κ (m-i+1) + T^(i-1) * seriesFrom κ m := by
  ext u
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, map_add,
    coeff_seriesFrom, PowerSeries.coeff_X_pow_mul']
  by_cases h : u < i-1
  · rw [Finset.sum_eq_single_of_mem (i-2-u) (Finset.mem_range.mpr (by omega))]
    · have hre := hm (i-2-u+1) (by omega)
      rw [show m-(i-2-u+1)=m-i+1+u by omega] at hre
      simp [hre, show i-2-(i-2-u)=u by omega, show ¬ i-1 ≤ u by omega]
    · intro j hj hne
      have := Finset.mem_range.mp hj
      simp [show u ≠ i-2-j by omega]
  · rw [Finset.sum_eq_zero (fun j hj => by
      have := Finset.mem_range.mp hj
      simp [show u ≠ i-2-j by omega])]
    simp [show i-1 ≤ u by omega, show m+(u-(i-1))=m-i+1+u by omega, add_self_binary]

noncomputable def countPrefix (κ : ℕ → F) (i : ℕ) : F :=
  ∑ j ∈ Finset.range (i-1), κ (j+1)

theorem countPrefix_mirror (κ : ℕ → F) (L i : ℕ) (hi : 1 ≤ i) (hL : i<L-1)
    (hm : ∀ j ≤ 2*L-1, κ (2*L-1-j) = κ j) :
    countPrefix κ (2*L-1-i) = countPrefix κ i + κ i := by
  let m := 2*L-1
  have hs : (∑ j ∈ Finset.range (m-1), κ (j+1)) = 0 := by
    have hsize : m-1=(L-1)+(L-1) := by dsimp [m]; omega
    rw [hsize, Finset.sum_range_add, ← Finset.sum_range_reflect (fun j => κ (L-1+j+1)) (L-1)]
    have hmirror :
        (∑ j ∈ Finset.range (L-1), κ (L-1+(L-1-1-j)+1)) =
          ∑ j ∈ Finset.range (L-1), κ (j+1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show L-1+(L-1-1-j)+1 = 2*L-1-(j+1) by omega, hm _ (by omega)]
    rw [hmirror]
    exact add_self_binary _
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => κ (j+1))
    (show m-i-1 ≤ m-1 by omega)
  have htail : ∑ j ∈ Finset.Ico (m-i-1) (m-1), κ (j+1) =
      ∑ j ∈ Finset.range i, κ (j+1) := by
    have H := Finset.sum_Ico_reflect (fun j => κ (j+1)) (m-i-1) (n := m-2)
      (m := m-1) (by omega)
    rw [show m-2+1-(m-1)=0 by omega, show m-2+1-(m-i-1)=i by omega,
      Nat.Ico_zero_eq_range] at H
    rw [← H]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [show m-2-j+1 = m-(j+1) by omega, hm _ (by dsimp [m] at *; omega)]
  have hrange : (∑ j ∈ Finset.range i, κ (j+1)) = countPrefix κ i + κ i := by
    conv_lhs => rw [show i = i-1+1 by omega]
    rw [Finset.sum_range_succ]
    simp only [countPrefix, show i-1+1=i by omega]
  rw [htail, hs, hrange] at hsplit
  change countPrefix κ (m-i) + (countPrefix κ i + κ i) = _ at hsplit
  calc
    _ = (countPrefix κ (m-i) + (countPrefix κ i + κ i)) + (countPrefix κ i + κ i) := by
      rw [add_assoc, add_self_binary, add_zero]
    _ = _ := by rw [hsplit, zero_add]

theorem weightedPrefix_closed (L : ℕ) (κ : ℕ → F) (m i : ℕ)
    (hi : 1 ≤ i) (him : i ≤ m) (hm : ∀ j ≤ m, κ (m-j) = κ j) :
    weightedPrefix L κ i = C₂ L (countPrefix κ i) * E L (i-1) +
      G L κ 0 + C₂ L (κ 0) + t L ^ i * G L κ i +
      G L κ (m-i+1) + t L ^ (i-1) * G L κ m := by
  have hf := congrArg (trunc L) (finite_forward κ i hi)
  have hr := congrArg (trunc L) (finite_reverse κ m i hi him hm)
  simp only [map_sum, map_add, map_mul, map_pow] at hf hr
  change (∑ j ∈ Finset.range (i-1), C₂ L (κ (j+1)) * t L ^ (j+1)) =
    G L κ 0 + C₂ L (κ 0) + t L ^ i * G L κ i at hf
  change (∑ j ∈ Finset.range (i-1), C₂ L (κ (j+1)) * t L ^ (i-2-j)) =
    G L κ (m-i+1) + t L ^ (i-1) * G L κ m at hr
  have hs : C₂ L (countPrefix κ i) * E L (i-1) =
      ∑ j ∈ Finset.range (i-1), C₂ L (κ (j+1)) * E L (i-1) := by
    simp only [countPrefix, map_sum, Finset.sum_mul]
  calc
    _ = C₂ L (countPrefix κ i) * E L (i-1) +
        (G L κ 0 + C₂ L (κ 0) + t L ^ i * G L κ i) +
        (G L κ (m-i+1) + t L ^ (i-1) * G L κ m) := by
      rw [hs, ← hf, ← hr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, weightedPrefix]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp only [E]
      have h : t L^(j+1) * t L^(i-2-j) = t L^(i-1) := by
        rw [← pow_add, show j+1+(i-2-j)=i-1 by omega]
      linear_combination C₂ L (κ (j+1)) * h
    _ = _ := by abel

end BlattnerAffine.Cubic

end
