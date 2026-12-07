/- GID: D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Vanishing of the signed sum of permutation roots forces divisibility by c(c-1). -/

import D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality
import Mathlib.GroupTheory.Perm.Centralizer

/-! Rivera's divisibility conjecture for the signed sum of permutation roots.

The signed cycle index includes fixed points. At each prime, local integrality of
a saturated cycle series and a factorial-weighted coefficient congruence rule out
vanishing in residues zero and one modulo the first prime power not dividing k.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots

open PowerSeries Finset Equiv
open D5.S1.Recurrence.Algebraic.DoldExponentialIntegrality

/-- The sum of the signs of permutations of Fin c whose kth power is one. -/
noncomputable def signedRoots (k c : ℕ) : ℤ := by
  classical
  exact ∑ σ ∈ (Finset.univ : Finset (Perm (Fin c))).filter (fun σ => σ ^ k = 1),
    (Perm.sign σ : ℤ)

private theorem pow_eq_one_iff_cycleType_dvd {c k : ℕ} (σ : Perm (Fin c)) :
    σ ^ k = 1 ↔ ∀ d ∈ σ.cycleType, d ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← σ.lcm_cycleType]
  exact Multiset.lcm_dvd

private theorem sign_as_cycle_product {c : ℕ} (σ : Perm (Fin c)) :
    Perm.sign σ = (σ.cycleType.map fun d => -(-1 : ℤˣ) ^ d).prod :=
  σ.sign_of_cycleType'

private noncomputable abbrev formalExp (B : PowerSeries ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst B

private noncomputable def reduce (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

private theorem reduce_zero (p : ℕ) : reduce p 0 = 0 := by simp [reduce]

private theorem reduce_nat (p m : ℕ) : reduce p (m : ℚ) = m := by simp [reduce]

private theorem reduce_mul {p : ℕ} {a b : ℚ} (ha : IsRIntegralRat p a)
    (hb : IsRIntegralRat p b) : reduce p (a * b) = reduce p a * reduce p b := by
  simpa only [reduce, IsRIntegralRat.toZMod] using IsRIntegralRat.toZMod_mul ha hb

private theorem reduce_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsRIntegralRat p (f i)) :
    reduce p (∑ i ∈ s, f i) = ∑ i ∈ s, reduce p (f i) :=
  IsRIntegralRat.toZMod_finset_sum s f hf (IsRIntegralRat.sum hf)

private theorem nat_local (p m : ℕ) : IsRIntegralRat p (m : ℚ) := by
  simp [IsRIntegralRat]

private theorem coeff_pow_reduce {p : ℕ} {B : PowerSeries ℚ}
    (hB : IsRIntegralPS p B) (j n : ℕ) :
    reduce p (coeff n (B ^ j)) = coeff n ((PowerSeries.mk (fun i => reduce p (coeff i B))) ^ j) := by
  have h := congrArg (coeff n) (IsRIntegralPS.toZModPS_pow hB j)
  simpa only [IsRIntegralPS.toZModPS, IsRIntegralRat.toZMod,
    reduce, coeff_mk] using h

private theorem factorial_mul_coeff_formalExp {B : PowerSeries ℚ}
    (h0 : constantCoeff B = 0) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (formalExp B) =
      ∑ j ∈ range (n+1), ((n.factorial / j.factorial : ℕ) : ℚ) * coeff n (B ^ j) := by
  rw [formalExp, expSeries_coeff B h0, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n := by simpa using hj
  have hfac : (((n.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ)) = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hle)
  rw [← hfac, mul_assoc]
  congr 1
  have hj0 : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Factorial-weighted exponential coefficients preserve the reduction of a local integral input. -/
private theorem factorial_mul_coeff_exp_reduce {p : ℕ} {B : PowerSeries ℚ}
    (h0 : constantCoeff B = 0) (hB : IsRIntegralPS p B)
    (hlin : ∀ i, i ≠ 1 → reduce p (coeff i B) = 0) (n : ℕ) :
    IsRIntegralRat p ((n.factorial : ℚ) * coeff n (formalExp B)) ∧
    reduce p ((n.factorial : ℚ) * coeff n (formalExp B)) =
      (reduce p (coeff 1 B)) ^ n := by
  rw [factorial_mul_coeff_formalExp h0]
  have hint (j : ℕ) : IsRIntegralRat p
      (((n.factorial / j.factorial : ℕ) : ℚ) * coeff n (B ^ j)) :=
    (nat_local p _).mul_coprime (hB.pow j n)
  refine ⟨IsRIntegralRat.sum (fun j _ => hint j), ?_⟩
  rw [reduce_sum _ _ (fun j _ => hint j)]
  have hseries : PowerSeries.mk (fun i => reduce p (coeff i B)) =
      monomial 1 (reduce p (coeff 1 B)) := by
    ext i
    by_cases hi : i = 1
    · subst i
      simp
    · simp [coeff_monomial, hlin i hi, hi]
  simp_rw [reduce_mul (nat_local p _) (hB.pow _ _), reduce_nat, coeff_pow_reduce hB,
    hseries, monomial_pow, mul_one]
  rw [sum_eq_single_of_mem n (by simp)]
  · simp [Nat.div_self (Nat.factorial_pos _)]
  · intro j _ hj
    simp [coeff_monomial, Ne.symm hj]

private theorem coeff_residue_mul_subst {h q r : ℕ} (hh : h ≠ 0) (hr : r < h)
    (F E : PowerSeries ℚ) :
    coeff (h*q+r) (F * E.subst (X ^ h)) =
      coeff q ((PowerSeries.mk (fun i => coeff (h*i+r) F)) * E) := by
  rw [coeff_mul, coeff_mul]
  let s := (antidiagonal (h*q+r)).filter (fun ij => h ∣ ij.2)
  calc
    _ = ∑ ij ∈ s, coeff ij.1 F * coeff ij.2 (E.subst (X ^ h)) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro ij hij hn
      have hnd : ¬ h ∣ ij.2 := fun hd => hn (mem_filter.mpr ⟨hij, hd⟩)
      simp [coeff_subst_X_pow hh, hnd]
    _ = _ := by
      symm
      refine sum_nbij' (fun ij : ℕ × ℕ => (h*ij.1+r, h*ij.2))
        (fun ij : ℕ × ℕ => (ij.1 / h, ij.2 / h)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i,j⟩ hij
        simp only [mem_antidiagonal] at hij
        exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by rw [← hij]; ring), dvd_mul_right h j⟩
      · rintro ⟨i,j⟩ hij
        have hs := mem_filter.mp hij
        have he := mem_antidiagonal.mp hs.1
        obtain ⟨b,rfl⟩ := hs.2
        have hmod := congrArg (· % h) he
        have hir : i % h = r := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hr] using hmod
        have hi : h*(i/h)+r = i := by
          rw [← hir]
          exact Nat.div_add_mod i h
        change (i/h, h*b/h) ∈ antidiagonal q
        rw [mem_antidiagonal, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hh)
        change h * (i / h + b) = h*q
        rw [Nat.mul_add]
        omega
      · rintro ⟨i,j⟩ _
        simp [Nat.mul_add_div (Nat.pos_of_ne_zero hh), Nat.div_eq_of_lt hr,
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
      · rintro ⟨i,j⟩ hij
        have hs := mem_filter.mp hij
        have he := mem_antidiagonal.mp hs.1
        obtain ⟨b,rfl⟩ := hs.2
        have hmod := congrArg (· % h) he
        have hir : i % h = r := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hr] using hmod
        change (h*(i/h)+r, h*(h*b/h)) = (i,h*b)
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh), ← hir, Nat.div_add_mod]
      · rintro ⟨i,j⟩ _
        simp [coeff_subst_X_pow hh, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private theorem rescale_formalExp (a : ℚ) {B : PowerSeries ℚ}
    (hB : constantCoeff B = 0) : rescale a (formalExp B) = formalExp (rescale a B) := by
  let hs : HasSubst ((a • X) : PowerSeries ℚ) := HasSubst.smul_X' a
  simp only [formalExp, rescale_eq_subst]
  exact subst_comp_subst_apply (.of_constantCoeff_zero hB) hs (exp ℚ)

private theorem factorial_mul_coeff_mul_exp_reduce {p : ℕ} {B G : PowerSeries ℚ}
    (h0 : constantCoeff B = 0) (hB : IsRIntegralPS p B)
    (hlin : ∀ i, i ≠ 1 → reduce p (coeff i B) = 0)
    (hG : IsRIntegralPS p G) (hG0 : coeff 0 G = 1)
    (hGpos : ∀ i, 0 < i → reduce p (coeff i G) = 0) (n : ℕ) :
    IsRIntegralRat p ((n.factorial : ℚ) * coeff n (G * formalExp B)) ∧
    reduce p ((n.factorial : ℚ) * coeff n (G * formalExp B)) =
      (reduce p (coeff 1 B)) ^ n := by
  let term : ℕ × ℕ → ℚ := fun ij => ((n.factorial / ij.2.factorial : ℕ) : ℚ) *
    (coeff ij.1 G * ((ij.2.factorial : ℚ) * coeff ij.2 (formalExp B)))
  have he : (n.factorial : ℚ) * coeff n (G * formalExp B) =
      ∑ ij ∈ antidiagonal n, term ij := by
    rw [coeff_mul, mul_sum]
    apply sum_congr rfl
    intro ij hij
    have hsum := mem_antidiagonal.mp hij
    have hle : ij.2 ≤ n := by omega
    have hfac : (((n.factorial / ij.2.factorial : ℕ) : ℚ) *
        (ij.2.factorial : ℚ)) = n.factorial := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hle)
    dsimp [term]
    rw [← hfac]
    ring
  have ht (ij : ℕ × ℕ) : IsRIntegralRat p (term ij) :=
    (nat_local p _).mul_coprime ((hG ij.1).mul_coprime
      (factorial_mul_coeff_exp_reduce h0 hB hlin ij.2).1)
  rw [he]
  refine ⟨IsRIntegralRat.sum (fun ij _ => ht ij), ?_⟩
  rw [reduce_sum _ _ (fun ij _ => ht ij)]
  simp_rw [term, reduce_mul (nat_local p _) ((hG _).mul_coprime
      (factorial_mul_coeff_exp_reduce h0 hB hlin _).1),
    reduce_mul (hG _) (factorial_mul_coeff_exp_reduce h0 hB hlin _).1, reduce_nat,
    (factorial_mul_coeff_exp_reduce h0 hB hlin _).2]
  rw [sum_eq_single_of_mem (0, n) (by simp)]
  · simp [hG0, reduce, Nat.div_self (Nat.factorial_pos _)]
  · intro ij hij hne
    have he := mem_antidiagonal.mp hij
    have hi : 0 < ij.1 := by
      by_contra! h
      have h1 : ij.1 = 0 := by omega
      exact hne (Prod.ext h1 (by omega))
    simp [hGpos _ hi]

private theorem reduce_mul_of_dvd {p h : ℕ} (hph : p ∣ h) {q : ℚ}
    (hq : IsRIntegralRat p q) : reduce p ((h : ℚ) * q) = 0 := by
  rw [reduce_mul (nat_local p h) hq, reduce_nat, (ZMod.natCast_eq_zero_iff h p).mpr hph, zero_mul]

/-- The normalized coefficient at any residue whose initial coefficient is one. -/
private theorem coeff_residue_exp_reduce {p h q r : ℕ} (hph : p ∣ h) (hr : r < h)
    {F A : PowerSeries ℚ} (hF : IsRIntegralPS p F) (hFr : coeff r F = 1)
    (hA0 : constantCoeff A = 0)
    (hA : IsRIntegralPS p (rescale (h : ℚ) A))
    (hlin : ∀ i, i ≠ 1 → reduce p (coeff i (rescale (h : ℚ) A)) = 0) :
    let x := (h : ℚ)^q * (q.factorial : ℚ) *
      coeff (h*q+r) (F * (formalExp A).subst (X ^ h))
    IsRIntegralRat p x ∧ reduce p x = (reduce p ((h : ℚ) * coeff 1 A)) ^ q := by
  let G : PowerSeries ℚ := rescale (h : ℚ) (PowerSeries.mk (fun i => coeff (h*i+r) F))
  have hG : IsRIntegralPS p G := by
    intro i
    simp only [G, coeff_rescale, coeff_mk, ← Nat.cast_pow]
    exact (nat_local p _).mul_coprime (hF _)
  have hG0 : coeff 0 G = 1 := by simp [G, hFr]
  have hGpos (i : ℕ) (hi : 0 < i) : reduce p (coeff i G) = 0 := by
    simp only [G, coeff_rescale, coeff_mk, ← Nat.cast_pow]
    exact reduce_mul_of_dvd (hph.trans (dvd_pow_self h hi.ne')) (hF _)
  have hB0 : constantCoeff (rescale (h : ℚ) A) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hA0]
  dsimp only
  rw [coeff_residue_mul_subst (by omega) hr]
  have he : (h : ℚ)^q * (q.factorial : ℚ) *
        coeff q ((PowerSeries.mk (fun i => coeff (h*i+r) F)) * formalExp A) =
      (q.factorial : ℚ) * coeff q (G * formalExp (rescale (h : ℚ) A)) := by
    rw [← rescale_formalExp _ hA0, ← map_mul, coeff_rescale]
    ring
  rw [he]
  simpa [coeff_rescale] using factorial_mul_coeff_mul_exp_reduce hB0 hA hlin hG hG0 hGpos q

private def signedWeight (k i : ℕ) : ℤ := if i ∣ k then -(-1 : ℤ)^i else 0

private def saturatedWeight (p k i : ℕ) : ℤ :=
  if ordCompl[p] i ∣ k then -(-1 : ℤ)^i else 0

private def cutoff (p k : ℕ) : ℕ := p ^ (padicValNat p k + 1)

private theorem dvd_iff_ordCompl_dvd_of_cutoff {p k i : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hi : ¬ cutoff p k ∣ i) :
    i ∣ k ↔ ordCompl[p] i ∣ k := by
  refine ⟨fun hd => (Nat.ordCompl_dvd i p).trans hd, fun hd => ?_⟩
  have hi0 : i ≠ 0 := fun he => hi (he ▸ dvd_zero _)
  have : Fact p.Prime := ⟨hp⟩
  have hle : padicValNat p i ≤ padicValNat p k := by
    unfold cutoff at hi
    rw [padicValNat_dvd_iff_le hi0, not_le] at hi
    omega
  have hpow : ordProj[p] i ∣ k := by
    rw [Nat.factorization_def i hp, padicValNat_dvd_iff_le hk]
    exact hle
  rw [← Nat.ordProj_mul_ordCompl_eq_self i p]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hpow hd
  exact ((Nat.coprime_ordCompl hp hi0).pow_left _)

private theorem saturatedWeight_local_dold {p k : ℕ} (hp : p.Prime) {m : ℕ} :
    (p : ℤ) ^ (padicValNat p m + 1) ∣
      saturatedWeight p k (p*m) - saturatedWeight p k m := by
  have he : ordCompl[p] (p * m) = ordCompl[p] m := by
    simpa using Nat.ordCompl_self_pow_mul m 1 hp
  by_cases hd : ordCompl[p] m ∣ k
  · simp only [saturatedWeight, he, hd, ite_true]
    by_cases ht : p = 2
    · subst p
      have hprod : Even (2*m) := even_iff_two_dvd.mpr (dvd_mul_right 2 m)
      by_cases hm : Even m
      · simp [hprod.neg_one_pow, hm.neg_one_pow]
      · have hnd : ¬ 2 ∣ m := mt even_iff_two_dvd.mpr hm
        have hm' : Odd m := (Nat.not_even_iff_odd).mp hm
        rw [padicValNat.eq_zero_of_not_dvd hnd, zero_add, pow_one,
          hprod.neg_one_pow, hm'.neg_one_pow]
        norm_num
    · rw [pow_mul, (hp.odd_of_ne_two ht).neg_one_pow, sub_self]
      exact dvd_zero _
  · simp [saturatedWeight, he, hd]

private theorem local_exp_of_weight {p : ℕ} (hp : p.Prime) (w : ℕ → ℤ)
    (hw : ∀ m, (p : ℤ)^(padicValNat p m + 1) ∣ w (p*m) - w m) :
    IsRIntegralPS p (formalExp (logInput w)) := by
  apply local_exp_of_log_difference p hp _ (logInput_zero w)
  intro n
  have : Fact p.Prime := ⟨hp⟩
  rw [map_sub, coeff_C_mul, coeff_subst_X_pow hp.ne_zero]
  simp only [Algebra.algebraMap_self_apply]
  by_cases hn : n = 0
  · subst n
    simpa [logInput] using IsRIntegralRat.zero p
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn]
    obtain ⟨m, rfl⟩ := hpn
    have hm : m ≠ 0 := by
      intro he
      apply hn
      simp [he]
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have he : coeff (p*m) (logInput w) - (p : ℚ)⁻¹ * coeff m (logInput w) =
        ((w (p*m) - w m : ℤ) : ℚ) / (p*m : ℕ) := by
      simp only [logInput, coeff_mk, Int.cast_sub, Nat.cast_mul]
      have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    apply local_int_div_nat p hp _ _ hn
    rw [padicValNat.mul hp.ne_zero hm, padicValNat_self, add_comm]
    exact hw m
  · rw [ite_eq_right hpn, mul_zero, sub_zero]
    simp only [logInput, coeff_mk]
    apply local_int_div_nat p hp _ _ hn
    simp [padicValNat.eq_zero_of_not_dvd hpn]

private theorem saturated_exp_integral {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsRIntegralPS p (formalExp (logInput (saturatedWeight p k))) :=
  local_exp_of_weight hp _ (fun _ => saturatedWeight_local_dold hp)

private noncomputable def correction (p k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => -(saturatedWeight p k (cutoff p k * j) : ℚ) /
    (cutoff p k * j : ℕ)

private theorem correction_constant (p k : ℕ) : constantCoeff (correction p k) = 0 := by
  simp [correction]

private theorem signed_log_decomposition {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    logInput (signedWeight k) = logInput (saturatedWeight p k) +
      (correction p k).subst (X ^ cutoff p k) := by
  let h := cutoff p k
  have hh : 0 < h := pow_pos hp.pos _
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬h ∣ k := pow_succ_padicValNat_not_dvd hk
  ext i
  rw [map_add, coeff_subst_X_pow hh.ne']
  simp only [logInput, correction, coeff_mk]
  by_cases hd : h ∣ i
  · obtain ⟨j, rfl⟩ := hd
    have hi : ¬ h*j ∣ k := fun hdiv => hnd ((dvd_mul_right h j).trans hdiv)
    have hd' : h ∣ h*j := dvd_mul_right h j
    rw [ite_eq_left hd', Nat.mul_div_cancel_left _ hh]
    simp [signedWeight, hi, neg_div, h]
  · rw [ite_eq_right hd, add_zero]
    simp only [signedWeight, saturatedWeight, dvd_iff_ordCompl_dvd_of_cutoff hp hk hd]

private theorem valuation_lt_cutoff_exponent {p k j : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hke : Even k) (hj : 2 ≤ j) :
    padicValNat p j < (padicValNat p k + 1) * (j-1) := by
  have hpow : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hlt : padicValNat p j < j :=
    Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le _).trans hpow)
  by_cases htwo : p = 2
  · subst p
    have : Fact (Nat.Prime 2) := ⟨hp⟩
    have hkv : 1 ≤ padicValNat 2 k := one_le_padicValNat_of_dvd hk hke.two_dvd
    have hm := Nat.mul_le_mul_right (j-1) (show 2 ≤ padicValNat 2 k + 1 by omega)
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow3 (v : ℕ) : v + 3 ≤ p ^ (v+1) := by
      induction v with
      | zero => simpa using hp3
      | succ v ih =>
        rw [pow_succ]
        have hm := Nat.mul_le_mul (show v+3 ≤ p^(v+1) from ih) hp3
        omega
    have hv : padicValNat p j < j-1 := by
      cases he : padicValNat p j with
      | zero => omega
      | succ v =>
        rw [he] at hpow
        have hm := hpow3 v
        omega
    have hm := Nat.mul_le_mul_right (j-1) (show 1 ≤ padicValNat p k + 1 by omega)
    exact hv.trans_le (by simpa only [one_mul] using hm)

private theorem correction_rescale_coeff {p k j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    coeff j (rescale (cutoff p k : ℚ) (correction p k)) =
      ((((cutoff p k : ℤ) ^ (j-1)) * -saturatedWeight p k (cutoff p k * j) : ℤ) : ℚ) / j := by
  have hh : (cutoff p k : ℚ) ≠ 0 := by
    positivity [show 0 < cutoff p k from pow_pos hp.pos _]
  have hcast : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  rw [coeff_rescale]
  simp only [correction, coeff_mk, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg,
    Nat.cast_mul]
  have he : j = j-1+1 := by omega
  conv_lhs => rw [show (cutoff p k : ℚ)^j = (cutoff p k : ℚ)^(j-1)*(cutoff p k : ℚ) by
    conv_lhs => rw [he]
    rw [pow_succ]]
  field_simp

private theorem correction_rescale_linear {p k : ℕ} (hp : p.Prime) :
    coeff 1 (rescale (cutoff p k : ℚ) (correction p k)) =
      (-1 : ℚ) ^ cutoff p k := by
  rw [correction_rescale_coeff hp (by decide)]
  have hc : ordCompl[p] (cutoff p k) = 1 := Nat.ordCompl_self_pow hp
  simp [saturatedWeight, hc]

private theorem correction_rescale_tail {p k j : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hke : Even k) (hj : 2 ≤ j) :
    let x := coeff j (rescale (cutoff p k : ℚ) (correction p k))
    IsRIntegralRat p x ∧ reduce p x = 0 := by
  dsimp only
  rw [correction_rescale_coeff hp (by omega)]
  let u : ℤ := (cutoff p k : ℤ) ^ (j-1) * -saturatedWeight p k (cutoff p k * j)
  change IsRIntegralRat p ((u : ℚ) / j) ∧ reduce p ((u : ℚ) / j) = 0
  have hpow : (p : ℤ) ^ (padicValNat p j + 1) ∣ (cutoff p k : ℤ) ^ (j-1) := by
    simp only [cutoff, Nat.cast_pow, ← pow_mul]
    exact pow_dvd_pow _ (valuation_lt_cutoff_exponent hp hk hke hj)
  obtain ⟨a,ha⟩ := hpow.trans (dvd_mul_right ((cutoff p k : ℤ) ^ (j-1))
    (-saturatedWeight p k (cutoff p k * j)))
  change u = (p : ℤ) ^ (padicValNat p j + 1) * a at ha
  let z := (p : ℤ) ^ padicValNat p j * a
  have hloc : IsRIntegralRat p ((z : ℚ) / j) :=
    local_int_div_nat p hp z j (by omega) (dvd_mul_right _ _)
  have he : (u : ℚ) / j = (p : ℚ) * ((z : ℚ) / j) := by
    rw [ha, pow_succ]
    simp only [z, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  rw [he]
  refine ⟨?_, reduce_mul_of_dvd (dvd_refl p) hloc⟩
  apply IsRIntegralRat.mul_coprime _ hloc
  simp [IsRIntegralRat]

private theorem saturated_exp_coeff {p k r : ℕ} (hr : r = 0 ∨ r = 1) :
    coeff r (formalExp (logInput (saturatedWeight p k))) = 1 := by
  rcases hr with rfl | rfl
  · rw [coeff_zero_eq_constantCoeff]
    exact expSeries_constant (logInput_zero _)
  · rw [formalExp, expSeries_coeff _ (logInput_zero _) 1]
    simp [Finset.sum_range_succ, logInput, saturatedWeight]

/-- The signed-cycle logarithm has the required normalized congruence in both residues. -/
private theorem signed_exp_residue_congruence {p k q r : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hke : Even k) (hr : r = 0 ∨ r = 1) :
    let h := cutoff p k
    let x := (h : ℚ)^q * (q.factorial : ℚ) *
      coeff (h*q+r) (formalExp (logInput (signedWeight k)))
    IsRIntegralRat p x ∧ reduce p x = ((-1 : ZMod p) ^ h) ^ q := by
  let h := cutoff p k
  have hph : p ∣ h := dvd_pow_self p (by omega)
  have hh : 1 < h := hp.one_lt.trans_le (Nat.le_of_dvd (pow_pos hp.pos _) hph)
  have hrh : r < h := by omega
  let A := correction p k
  let F := formalExp (logInput (saturatedWeight p k))
  have hA0 : constantCoeff A = 0 := correction_constant p k
  have hB0 : coeff 0 (rescale (h : ℚ) A) = 0 := by
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, hA0]
  have hB1 : coeff 1 (rescale (h : ℚ) A) = (-1 : ℚ) ^ h := correction_rescale_linear hp
  have hB : IsRIntegralPS p (rescale (h : ℚ) A) := by
    intro i
    rcases i with _ | i
    · rw [hB0]
      exact IsRIntegralRat.zero p
    rcases i with _ | i
    · rw [hB1]
      have : Fact p.Prime := ⟨hp⟩
      apply (localRat_iff_val_nonneg p hp _).mpr
      rw [padicValRat.pow, padicValRat.neg, padicValRat.one, mul_zero]
    · exact (correction_rescale_tail hp hk hke (j := i+2) (by omega)).1
  have hlin (i : ℕ) (hi : i ≠ 1) :
      reduce p (coeff i (rescale (h : ℚ) A)) = 0 := by
    by_cases hi0 : i = 0
    · subst i
      simp [hB0, reduce]
    · exact (correction_rescale_tail hp hk hke (by omega)).2
  have hprod : formalExp (logInput (signedWeight k)) =
      F * (formalExp A).subst (X ^ h) := by
    unfold formalExp
    rw [signed_log_decomposition hp hk,
      expSeries_add (logInput_zero _) (by rw [constantCoeff_subst_X_pow (by omega), hA0, map_zero]),
      expSeries_subst A hA0 h (by omega)]
  dsimp only
  rw [hprod]
  have hmain := coeff_residue_exp_reduce (q := q) hph hrh
    (saturated_exp_integral hp k) (saturated_exp_coeff hr) hA0 hB hlin
  have hfirst : (h : ℚ) * coeff 1 A = (-1 : ℚ) ^ h := by
    rw [coeff_rescale, pow_one] at hB1
    exact hB1
  have hred (z : ℤ) : reduce p (z : ℚ) = (z : ZMod p) := by simp [reduce]
  have heq : reduce p ((-1 : ℚ)^h) = (-1 : ZMod p)^h := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using hred ((-1 : ℤ)^h)
  rw [hfirst, heq] at hmain
  exact hmain

private theorem signed_exp_residue_nonzero {p k q r : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hke : Even k) (hr : r = 0 ∨ r = 1) :
    coeff (cutoff p k * q + r) (formalExp (logInput (signedWeight k))) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hz
  have hc := (signed_exp_residue_congruence (q := q) hp hk hke hr).2
  rw [hz, mul_zero] at hc
  have hne : ((-1 : ZMod p) ^ cutoff p k) ^ q ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact hne (by simpa [reduce] using hc.symm)

private theorem divisibility_of_signed_exp_zero {k c : ℕ} (hk : 0 < k) (hke : Even k)
    (hc : 2 ≤ c) (hz : coeff c (formalExp (logInput (signedWeight k))) = 0) :
    c * (c - 1) ∣ k := by
  have hcop : c.Coprime (c - 1) := (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right c)
  have ha : ∀ p : ℕ, p.Prime → ¬cutoff p k ∣ c := by
    intro p hp hd
    obtain ⟨q,hq⟩ := hd
    exact signed_exp_residue_nonzero (q := q) (r := 0) hp hk.ne' hke (Or.inl rfl)
      (by simpa [← hq] using hz)
  have hb : ∀ p : ℕ, p.Prime → ¬cutoff p k ∣ c - 1 := by
    intro p hp hd
    obtain ⟨q,hq⟩ := hd
    have he : c = cutoff p k * q + 1 := by omega
    exact signed_exp_residue_nonzero (q := q) (r := 1) hp hk.ne' hke (Or.inr rfl)
      (by simpa [← he] using hz)
  have dvd_criterion (d : ℕ) (hd : d ≠ 0)
      (h : ∀ p : ℕ, p.Prime → ¬cutoff p k ∣ d) : d ∣ k := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p m hp hm
    have : Fact p.Prime := ⟨hp⟩
    have hlt := h p hp
    rw [cutoff, padicValNat_dvd_iff_le hd, not_le] at hlt
    rw [padicValNat_dvd_iff_le hd] at hm
    rw [padicValNat_dvd_iff_le hk.ne']
    omega
  exact hcop.mul_dvd_of_dvd_of_dvd (dvd_criterion c (by omega) ha)
    (dvd_criterion (c-1) (by omega) hb)

private theorem coeff_exp_monomial {i : ℕ} (hi : i ≠ 0) (a : ℚ) (d : ℕ) :
    coeff d (formalExp (monomial i a)) =
      if i ∣ d then a ^ (d / i) / ((d / i).factorial : ℚ) else 0 := by
  have hs : HasSubst ((X : PowerSeries ℚ) ^ i) := .X_pow hi
  have hmono : (a • ((X : PowerSeries ℚ) ^ i)) = monomial i a := by
    ext n
    simp [coeff_monomial, coeff_X_pow]
  have hsubst : formalExp (monomial i a) =
      subst ((X : PowerSeries ℚ) ^ i) (rescale a (exp ℚ)) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' a) hs,
      subst_smul hs, subst_X hs, hmono]
  rw [hsubst, coeff_subst_X_pow hi, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv, mul_comm]

private theorem coeff_exp_congr {B G : PowerSeries ℚ}
    (hB : constantCoeff B = 0) (hG : constantCoeff G = 0)
    (c : ℕ) (htr : trunc (c + 1) B = trunc (c + 1) G) :
    coeff c (formalExp B) = coeff c (formalExp G) := by
  simp only [formalExp, expSeries_coeff _ hB, expSeries_coeff _ hG]
  apply sum_congr rfl
  intro j _
  have h : trunc (c + 1) (B ^ j) = trunc (c + 1) (G ^ j) := by
    rw [← trunc_trunc_pow B, htr, trunc_trunc_pow]
  have hcoeff := congrArg (Polynomial.coeff · c) h
  simpa [coeff_trunc] using congrArg (· / (j.factorial : ℚ))
    (show coeff c (B ^ j) = coeff c (G ^ j) by simpa [coeff_trunc] using hcoeff)

private theorem exp_sum_monomial (a : ℕ → ℚ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ≠ 0) :
    formalExp (∑ i ∈ s, monomial i (a i)) =
      ∏ i ∈ s, formalExp (monomial i (a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [formalExp, subst_zero_eq_C_constantCoeff]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, formalExp, expSeries_add]
    · exact congrArg (formalExp (monomial i (a i)) * ·)
        (ih (fun j hj => hs j (mem_insert_of_mem hj)))
    · rw [← coeff_zero_eq_constantCoeff, coeff_monomial]
      simp [Ne.symm (hs i (mem_insert_self i s))]
    · rw [← coeff_zero_eq_constantCoeff, map_sum]
      exact sum_eq_zero fun j hj => by simp [coeff_monomial, Ne.symm (hs j (mem_insert_of_mem hj))]

private noncomputable def partitionTerm {c : ℕ} (a : ℕ → ℚ) (p : Nat.Partition c) : ℚ :=
  ∏ i ∈ p.parts.toFinset, a i ^ p.parts.count i / ((p.parts.count i).factorial : ℚ)

private theorem partition_of_antidiag {c : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Icc 1 c).finsuppAntidiag c) (hd : ∀ i ∈ Icc 1 c, i ∣ l i) :
    ∃ p : Nat.Partition c, p.toFinsuppAntidiag = l := by
  obtain ⟨hsum, hs⟩ := mem_finsuppAntidiag.mp hl
  have hr (i : ℕ) (hi : l i / i ≠ 0) : i ∈ Icc 1 c :=
    hs (Finsupp.mem_support_iff.mpr (fun h => hi (by simp [h])))
  let f := Finsupp.onFinset (Icc 1 c) (fun i => l i / i) hr
  have hsub : f.support ⊆ Icc 1 c :=
    fun i hi => hr i (Finsupp.mem_support_iff.mp hi)
  have hf (i : ℕ) : f i * i = l i := by
    change l i / i * i = l i
    by_cases hi : i ∈ Icc 1 c
    · exact Nat.div_mul_cancel (hd i hi)
    · have hz := Finsupp.notMem_support_iff.mp (fun h => hi (hs h))
      simp [hz]
  refine ⟨⟨f.toMultiset, fun {i} hi => ?_, ?_⟩, Finsupp.ext fun i => ?_⟩
  · exact (mem_Icc.mp (hsub ((Finsupp.mem_toMultiset _ _).mp hi))).1
  · rw [Finsupp.sum_toMultiset, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    change (∑ i ∈ Icc 1 c, f i * i) = c
    simpa only [hf] using hsum
  · change f.toMultiset.count i * i = l i
    simpa only [Finsupp.count_toMultiset] using hf i

private theorem coeff_exp_partition (a : ℕ → ℚ) (ha : a 0 = 0) (c : ℕ) :
    coeff c (formalExp (PowerSeries.mk a)) = ∑ p : Nat.Partition c, partitionTerm a p := by
  classical
  let s := Icc 1 c
  let G := ∑ i ∈ s, monomial i (a i)
  have hG (j : ℕ) : coeff j G = if j ∈ s then a j else 0 := by
    simp [G, map_sum, coeff_monomial]
  have hs (i : ℕ) (hi : i ∈ s) : i ≠ 0 := by
    have := (mem_Icc.mp hi).1
    omega
  have hGc : constantCoeff G = 0 := by
    simp [← coeff_zero_eq_constantCoeff, hG, s]
  have htr : trunc (c + 1) (PowerSeries.mk a) = trunc (c + 1) G := by
    ext j
    rw [coeff_trunc, coeff_trunc, coeff_mk, hG]
    by_cases hj : j = 0
    · simp [hj, ha, s]
    · by_cases hjc : j < c + 1
      · have hjmem : j ∈ s := mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hjc, hjmem]
      · simp [hjc]
  rw [coeff_exp_congr (by simpa) hGc c htr, show G = _ from rfl,
    exp_sum_monomial a s hs, coeff_prod]
  let good (l : ℕ →₀ ℕ) := ∀ i ∈ s, i ∣ l i
  let term (l : ℕ →₀ ℕ) := ∏ i ∈ s, a i ^ (l i / i) / ((l i / i).factorial : ℚ)
  calc
    _ = ∑ l ∈ (s.finsuppAntidiag c).filter good, term l := by
      rw [sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases hl : good l
      · rw [ite_eq_left hl]
        exact prod_congr rfl fun i hi => by
          rw [coeff_exp_monomial (hs i hi), ite_eq_left (hl i hi)]
      · rw [ite_eq_right hl]
        dsimp [good] at hl
        push Not at hl
        obtain ⟨i, hi, hnd⟩ := hl
        exact prod_eq_zero hi (by rw [coeff_exp_monomial (hs i hi), ite_eq_right hnd])
    _ = _ := by
      symm
      refine sum_bij (fun p _ => p.toFinsuppAntidiag) ?_ ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨p.toFinsuppAntidiag_mem_finsuppAntidiag,
          fun i _ => dvd_mul_left i (p.parts.count i)⟩
      · intro p _ q _ h
        exact Nat.Partition.toFinsuppAntidiag_injective c h
      · intro l hl
        obtain ⟨p, hp⟩ := partition_of_antidiag (mem_filter.mp hl).1 (mem_filter.mp hl).2
        exact ⟨p, mem_univ _, hp⟩
      · intro p _
        have hp : p.parts.toFinset ⊆ s :=
          fun i hi => mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hi),
            p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩
        unfold partitionTerm term
        rw [prod_subset hp (f := fun i => a i ^ p.parts.count i /
            ((p.parts.count i).factorial : ℚ)) (fun i _ hi => by
              simp [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h))])]
        exact prod_congr rfl fun i hi => by
          change _ = a i ^ (p.parts.count i * i / i) / ((p.parts.count i * i / i).factorial : ℚ)
          rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hs i hi))]

private def countFactorials (m : Multiset ℕ) : ℕ :=
  ∏ i ∈ m.toFinset, (m.count i).factorial

private noncomputable def partSign (k : ℕ) (m : Multiset ℕ) : ℚ :=
  (m.map fun i => (signedWeight k i : ℚ)).prod

private theorem partitionTerm_eq_div (k : ℕ) {c : ℕ} (p : Nat.Partition c) :
    partitionTerm (fun i => (signedWeight k i : ℚ) / i) p =
      partSign k p.parts / ((p.parts.prod * countFactorials p.parts : ℕ) : ℚ) := by
  simp only [partitionTerm, partSign, countFactorials, Nat.cast_mul, Nat.cast_prod,
    div_pow, Finset.prod_div_distrib, Finset.prod_multiset_map_count,
    Finset.prod_multiset_count p.parts, Nat.cast_pow, div_div, Finset.prod_mul_distrib]

private theorem countFactorials_add_ones (m : Multiset ℕ) (t : ℕ) (h1 : 1 ∉ m) :
    countFactorials (m + Multiset.replicate t 1) = t.factorial * countFactorials m := by
  classical
  have hm : 1 ∉ m.toFinset := fun h => h1 (Multiset.mem_toFinset.mp h)
  cases t with
  | zero => simp
  | succ t =>
    have hs : (Multiset.replicate (t + 1) 1).toFinset = {1} := by
      ext i
      simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      omega
    unfold countFactorials
    rw [Multiset.toFinset_add, hs, Finset.union_singleton, prod_insert hm]
    simp only [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem h1, zero_add]
    congr 1
    exact prod_congr rfl fun i hi => by
      have hne : 1 ≠ i := fun h => hm (h.symm ▸ hi)
      rw [Multiset.count_replicate, ite_eq_right hne, add_zero]

private theorem partition_parts_split {c : ℕ} (p : Nat.Partition c) :
    let m := p.parts.filter (fun i => 2 ≤ i)
    m.sum ≤ c ∧ (∀ i ∈ m, 2 ≤ i) ∧
      p.parts = m + Multiset.replicate (c - m.sum) 1 := by
  dsimp only
  let m := p.parts.filter (fun i => 2 ≤ i)
  have hfilter : p.parts.filter (fun i => ¬ 2 ≤ i) = p.parts.filter (Eq 1) := by
    apply Multiset.filter_congr
    intro i hi
    have := p.parts_pos hi
    omega
  have hsplit : m + Multiset.replicate (p.parts.count 1) 1 = p.parts := by
    rw [← Multiset.filter_eq p.parts 1, ← hfilter]
    exact Multiset.filter_add_not _ _
  have hsum : m.sum + p.parts.count 1 = c := by
    simpa [Multiset.sum_add, Multiset.sum_replicate, p.parts_sum] using
      congrArg Multiset.sum hsplit
  change m.sum ≤ c ∧ (∀ i ∈ m, 2 ≤ i) ∧ _
  refine ⟨by omega, fun i hi => (Multiset.mem_filter.mp hi).2, ?_⟩
  rw [show c - m.sum = p.parts.count 1 by omega, hsplit]

private def fullCyclePartition {c : ℕ} (σ : Perm (Fin c)) : Nat.Partition c :=
  ⟨σ.partition.parts, σ.partition.parts_pos, σ.partition.parts_sum.trans (Fintype.card_fin c)⟩

private theorem fullCyclePartition_parts {c : ℕ} (σ : Perm (Fin c)) :
    (fullCyclePartition σ).parts =
      σ.cycleType + Multiset.replicate (c - σ.cycleType.sum) 1 := by
  change σ.partition.parts = _
  rw [Equiv.Perm.parts_partition, Fintype.card_fin, Equiv.Perm.sum_cycleType]

private theorem card_partition_mul {c : ℕ} (p : Nat.Partition c) :
    #((univ : Finset (Perm (Fin c))).filter
      (fun σ => fullCyclePartition σ = p)) *
        (p.parts.prod * countFactorials p.parts) = c.factorial := by
  classical
  let m := p.parts.filter (fun i => 2 ≤ i)
  obtain ⟨hm, hpos, hparts⟩ := partition_parts_split p
  change m.sum ≤ c at hm
  change ∀ i ∈ m, 2 ≤ i at hpos
  change p.parts = m + Multiset.replicate (c - m.sum) 1 at hparts
  have hcycle : ∀ σ : Perm (Fin c),
      (fullCyclePartition σ) = p ↔ σ.cycleType = m := by
    intro σ
    have hs := fullCyclePartition_parts σ
    constructor
    · intro h
      have ht := congrArg (fun p : Nat.Partition c => p.parts.filter (fun i => 2 ≤ i)) h
      rw [hs, Multiset.filter_add, Multiset.filter_eq_self.mpr
        (fun _ hi => Equiv.Perm.two_le_of_mem_cycleType hi),
        Multiset.filter_eq_nil.mpr (by simp [Multiset.mem_replicate]), add_zero] at ht
      exact ht
    · intro h
      exact Nat.Partition.ext (by rw [hs, h, hparts])
  have h1 : 1 ∉ m := fun h => by have := hpos 1 h; omega
  simp_rw [hcycle]
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin c) m
  rw [Fintype.card_fin, ite_eq_left ⟨hm, hpos⟩] at hcard
  have hden : p.parts.prod * countFactorials p.parts =
      (c - m.sum).factorial * m.prod * countFactorials m := by
    rw [hparts, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one,
      countFactorials_add_ones _ _ h1]
    ac_rfl
  rw [hden]
  exact hcard

private theorem partSign_perm (k c : ℕ) (σ : Perm (Fin c)) :
    partSign k (fullCyclePartition σ).parts =
      if σ ^ k = 1 then ((Perm.sign σ : ℤ) : ℚ) else 0 := by
  classical
  rw [fullCyclePartition_parts, partSign, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate]
  have h1 : (signedWeight k 1 : ℚ) = 1 := by norm_num [signedWeight]
  rw [h1, one_pow, mul_one]
  by_cases hroot : σ ^ k = 1
  · rw [ite_eq_left hroot]
    have h := (pow_eq_one_iff_cycleType_dvd σ).mp hroot
    calc
      _ = ((σ.cycleType.map fun i => ((-(-1 : ℤˣ) ^ i : ℤˣ) : ℤ)).map
          (Int.castRingHom ℚ)).prod := by
        rw [Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro i hi
        simp [signedWeight, h i hi]
      _ = _ := by
        rw [Multiset.prod_hom _ (Int.castRingHom ℚ), sign_as_cycle_product]
        exact congrArg (fun z : ℤ => (z : ℚ))
          (Multiset.prod_hom' σ.cycleType (Units.coeHom ℤ) (fun i => -(-1 : ℤˣ) ^ i))
  · rw [ite_eq_right hroot]
    have h := mt (pow_eq_one_iff_cycleType_dvd σ).mpr hroot
    push Not at h
    obtain ⟨d, hd, hnd⟩ := h
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨d, hd, by simp [signedWeight, hnd]⟩)

private theorem signedRoots_eq_partition_sum (k c : ℕ) :
    (signedRoots k c : ℚ) = (c.factorial : ℚ) *
      ∑ p : Nat.Partition c, partitionTerm (fun i => (signedWeight k i : ℚ) / i) p := by
  classical
  have hsigned : (signedRoots k c : ℚ) = ∑ σ : Perm (Fin c), partSign k (fullCyclePartition σ).parts := by
    simp only [partSign_perm, signedRoots, Int.cast_sum, sum_filter]
    exact sum_congr rfl fun σ _ => by split_ifs <;> simp
  rw [hsigned, ← sum_fiberwise_of_maps_to (s := (univ : Finset (Perm (Fin c))))
    (t := (univ : Finset (Nat.Partition c))) (g := fullCyclePartition) (fun _ _ => mem_univ _), mul_sum]
  apply sum_congr rfl
  intro p _
  have hden : (0 : ℚ) < (p.parts.prod * countFactorials p.parts : ℕ) := by
    exact_mod_cast (show 0 < p.parts.prod * countFactorials p.parts from
      Nat.mul_pos (Multiset.prod_pos fun i hi => p.parts_pos hi) (prod_pos fun i _ => Nat.factorial_pos _))
  have hcount := card_partition_mul p
  have hcountQ :
      ((#((univ : Finset (Perm (Fin c))).filter (fun σ => fullCyclePartition σ = p)) : ℕ) : ℚ) *
        ((p.parts.prod * countFactorials p.parts : ℕ) : ℚ) = c.factorial := by
    exact_mod_cast hcount
  calc
    _ = ∑ σ ∈ univ.filter (fun σ => fullCyclePartition σ = p), partSign k p.parts := by
      exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, partitionTerm_eq_div, ← hcountQ]
      field_simp

/-- The signed cycle index for the actual permutations of `Fin c`. -/
private theorem signedCycleIndex (k c : ℕ) :
    coeff c (formalExp (logInput (signedWeight k))) =
      (signedRoots k c : ℚ) / (c.factorial : ℚ) := by
  rw [logInput, coeff_exp_partition _ (by simp), signedRoots_eq_partition_sum]
  have hfac : (c.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Rivera's Conjecture 1.4 on the signed sum of permutation roots. -/
theorem result (k c : ℕ) (hk : 0 < k) (hke : Even k) (hc : 2 ≤ c)
    (hz : signedRoots k c = 0) : c * (c - 1) ∣ k := by
  apply divisibility_of_signed_exp_zero hk hke hc
  simp [signedCycleIndex, hz]

end D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots
