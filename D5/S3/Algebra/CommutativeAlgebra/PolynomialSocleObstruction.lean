/- GID: D5/S3/Algebra/CommutativeAlgebra/PolynomialSocleObstruction
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/PolynomialSocleObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A socle coefficient at the least positive degree forces an embedded prime. -/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! A local obstruction to unmixedness and detection of vanishing at minimal primes. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction

open Polynomial

set_option autoImplicit false

variable {B : Type*} [CommRing B]

private theorem monic_factor_of_socle_coefficient
    {J : Ideal B[X]} {m : Ideal B} {d : ℕ}
    (hmin : ∀ g ∈ J, g.natDegree < d → g = 0)
    {f : B[X]} (hf : f ∈ J) (hdeg : f.natDegree ≤ d)
    {h : B} (hne : h ≠ 0) (hcoeff : f.coeff d = h)
    (hann : ∀ a ∈ m, a * h = 0)
    (hspan : ∀ z : B, (∀ a ∈ m, a * z = 0) → ∃ b : B, b * h = z) :
    ∃ F : B[X], F.Monic ∧ F * C h = f := by
  classical
  have hkill (a : B) (ha : a ∈ m) : C a * f = 0 := by
    by_contra hnonzero
    have hle := (natDegree_C_mul_le a f).trans hdeg
    have hlt : (C a * f).natDegree < d := by
      apply lt_of_le_of_ne hle
      intro heq
      apply (leadingCoeff_ne_zero.mpr hnonzero)
      rw [← coeff_natDegree, heq, coeff_C_mul, hcoeff, hann a ha]
    exact hnonzero (hmin _ (J.mul_mem_left _ hf) hlt)
  have hcoeffkill (i : ℕ) (a : B) (ha : a ∈ m) : a * f.coeff i = 0 := by
    simpa only [coeff_C_mul, coeff_zero] using congrArg (fun p : B[X] => p.coeff i) (hkill a ha)
  choose b hb using fun i : ℕ => hspan (f.coeff i) (hcoeffkill i)
  let q : B[X] := ∑ i ∈ Finset.range d, monomial i (b i)
  have hq : q.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le (b i)).trans (Finset.mem_range.mp hi).le
  have hqd : q.coeff d = 0 := by
    change (lcoeff B d) (∑ i ∈ Finset.range d, monomial i (b i)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [coeff_monomial, (Finset.mem_range.mp hi).ne]
  have hF : (X ^ d + q).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one d
      (natDegree_add_le_of_degree_le (natDegree_X_pow_le d) hq) (by simp [hqd])
  refine ⟨X ^ d + q, hF, ?_⟩
  have hfd : f.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (hcoeff ▸ hne)
  conv_rhs => rw [f.as_sum_range, hfd, Finset.sum_range_succ, hcoeff]
  rw [add_mul, add_comm, X_pow_mul_C, C_mul_X_pow_eq_monomial]
  dsimp only [q]
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [monomial_mul_C, hb i]

/-- A nonzero socle leading coefficient at the least positive degree forces an associated
prime strictly above the radical when that coefficient generates the socle. -/
theorem exists_embedded_associatedPrime [IsNoetherianRing B]
    {J : Ideal B[X]} {m : Ideal B} [m.IsMaximal] (hrad : J.radical = m.map C)
    {d : ℕ} (hd : 0 < d) (hmin : ∀ g ∈ J, g.natDegree < d → g = 0)
    {f : B[X]} (hf : f ∈ J) (hdeg : f.natDegree ≤ d)
    {h : B} (hne : h ≠ 0) (hcoeff : f.coeff d = h)
    (hann : ∀ a ∈ m, a * h = 0)
    (hspan : ∀ z : B, (∀ a ∈ m, a * z = 0) → ∃ b : B, b * h = z) :
    ∃ P : Ideal B[X], IsAssociatedPrime P (B[X] ⧸ J) ∧ J.radical < P := by
  obtain ⟨F, hF, hfactor⟩ := monic_factor_of_socle_coefficient hmin hf hdeg hne hcoeff hann hspan
  let x : B[X] ⧸ J := Ideal.Quotient.mk J (C h)
  have hx : x ≠ 0 := by
    intro hx
    have hC := hmin (C h) (Ideal.Quotient.eq_zero_iff_mem.mp hx) (by simpa using hd)
    exact hne (C_injective (hC.trans C_0.symm))
  obtain ⟨P, hP, hannP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B[X] x hx
  have hFP : F ∈ P := by
    apply hannP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk J _ * Ideal.Quotient.mk J (C h) = 0
    rw [← map_mul, hfactor]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hJP : J ≤ P := by
    simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using hP.annihilator_le
  refine ⟨P, hP, lt_of_le_of_ne (hP.isPrime.radical_le_iff.mpr hJP) ?_⟩
  intro heq
  have hFm : F ∈ m.map C := by rwa [← hrad, heq]
  have hone : (1 : B) ∈ m := hF.coeff_natDegree ▸ Ideal.mem_map_C_iff.mp hFm F.natDegree
  exact (inferInstance : m.IsMaximal).ne_top (m.eq_top_iff_one.mpr hone)

/-- For an Artinian local coefficient ring with simple socle, absence of embedded primes
forces an ideal of liftable degree-`d` coefficients to vanish. -/
theorem coefficientIdeal_eq_bot_of_unmixed [IsArtinianRing B] [IsLocalRing B]
    {J : Ideal B[X]} {H : Ideal B}
    (hrad : J.radical = (IsLocalRing.maximalIdeal B).map C)
    (hunmixed : ∀ P : Ideal B[X], IsAssociatedPrime P (B[X] ⧸ J) → J.IsMinimalPrime P)
    {d : ℕ} (hd : 0 < d) (hmin : ∀ g ∈ J, g.natDegree < d → g = 0)
    (hlift : ∀ h ∈ H, ∃ f ∈ J, f.natDegree ≤ d ∧ f.coeff d = h)
    (hsimple : ∀ h : B, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal B, a * h = 0) →
      ∀ z : B, (∀ a ∈ IsLocalRing.maximalIdeal B, a * z = 0) → ∃ b : B, b * h = z) :
    H = ⊥ := by
  classical
  by_contra hH
  let m := IsLocalRing.maximalIdeal B
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
  have hvanish : ∃ n : ℕ, m ^ n * H = ⊥ := ⟨n, by rw [show m ^ n = 0 from hn]; simp⟩
  have hfirst := Nat.find_spec hvanish
  have hpos : Nat.find hvanish ≠ 0 := fun hz => hH (by simpa [hz] using hfirst)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : m ^ k * H ≠ ⊥ := by
    intro hkzero
    have hle := Nat.find_min' hvanish hkzero
    exact (Nat.not_succ_le_self k) (hk ▸ hle)
  obtain ⟨h, hh, hne⟩ := (m ^ k * H).ne_bot_iff.mp hprev
  have hann : ∀ a ∈ m, a * h = 0 := by
    intro a ha
    have hmul := Ideal.mul_mem_mul ha hh
    rw [← mul_assoc, ← pow_succ'] at hmul
    change a * h ∈ m ^ k.succ * H at hmul
    rw [← hk, hfirst] at hmul
    exact hmul
  obtain ⟨f, hf, hdeg, hcoeff⟩ := hlift h (Ideal.mul_le_right hh)
  obtain ⟨P, hP, hlt⟩ :=
    exists_embedded_associatedPrime hrad hd hmin hf hdeg hne hcoeff hann (hsimple h hne hann)
  have hprime : J.radical.IsPrime := hrad ▸ (inferInstance : (m.map C).IsPrime)
  exact hlt.not_ge ((hunmixed P hP).2 ⟨hprime, Ideal.le_radical⟩ hlt.le)

/-- In a Noetherian ring whose associated primes are all minimal, an ideal vanishes
if every element of it vanishes in every localization at a minimal prime. -/
theorem ideal_eq_bot_of_vanishes_at_minimalPrimes [IsNoetherianRing B] {H : Ideal B}
    (hunmixed : ∀ P : Ideal B, IsAssociatedPrime P B → IsMinimalPrime P)
    (hlocal : ∀ (P : Ideal B) [P.IsPrime], IsMinimalPrime P →
      ∀ z ∈ H, algebraMap B (Localization.AtPrime P) z = 0) :
    H = ⊥ := by
  by_contra hH
  obtain ⟨z, hz, hne⟩ := H.ne_bot_iff.mp hH
  obtain ⟨P, hP, hann⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B z hne
  let : P.IsPrime := hP.isPrime
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) z).mp
    (hlocal P (hunmixed P hP) z hz)
  exact s.property (hann (by simpa only [Submodule.mem_colon_singleton, Submodule.mem_bot,
    smul_eq_mul] using hs))

end D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
