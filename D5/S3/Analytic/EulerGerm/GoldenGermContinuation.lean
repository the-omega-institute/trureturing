/- GID: D5/S3/Analytic/EulerGerm/GoldenGermContinuation
   generality: I
   mirror-B: D5/B/S3/Analytic/EulerGerm/GoldenGermContinuation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed zeta factorization and unique normal continuation to the right half-plane. -/

import D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
import D5.S3.Analytic.EulerGerm.GermProductAnalytic
import D5.S3.Analytic.Isolation.MeromorphicContinuationUniqueness

/-! Restoration of the finite zeta factors and continuation of the golden Euler germ. -/

noncomputable section

namespace D5.S3.Analytic.EulerGerm.GoldenGermContinuation

open D5.S3.Analytic.GoldenEulerBeta GoldenLocalFactor GoldenCorrectedProduct
open EvaluatedEulerCertificate FiniteIntegerEulerCancellation GermProductConvergence
open GermProductNonvanishingAboveTwoThirds GermProductAnalytic
open D5.S3.Analytic.Isolation.MeromorphicContinuationUniqueness
open Filter Topology

variable {M N : ℕ}

/-- Weight of a positive-degree monomial in the first M excited modes. -/
def modeWeight (u : FunctionMode (Fin M) N) : ℝ :=
  ∑ j : Fin M, (u.val j : ℝ) * o5Beta (j.val + 1)

private theorem weight_lower (u : FunctionMode (Fin M) N) :
    Real.goldenRatio ^ 2 ≤ modeWeight u := by
  have h : (1 : ℝ) ≤ ∑ j, (u.val j : ℝ) := by exact_mod_cast u.property.1
  calc
    _ ≤ (∑ j, (u.val j : ℝ)) * Real.goldenRatio ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h
    _ ≤ _ := by
      rw [Finset.sum_mul, modeWeight]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
          (o5_beta_succ_ge_golden_sq_add j.val)) (Nat.cast_nonneg _)

private theorem mode_value (u : FunctionMode (Fin M) N) (p : Nat.Primes) (s : ℂ) :
    monomialValue u.val (point (fun j => o5Beta (j.val + 1)) p s) =
      (p : ℂ) ^ (-s * (modeWeight u : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp, ← Complex.natCast_log]
  simp only [monomialValue, point, ← Complex.exp_nat_mul, ← Complex.exp_sum]
  congr 1
  simp only [modeWeight, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem mode_domain (u : FunctionMode (Fin M) N) (s : ℂ)
    (hs : 1 / Real.goldenRatio ^ 2 < s.re) : 1 < ((modeWeight u : ℂ) * s).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < Real.goldenRatio ^ 2)).mp hs).trans_le
    (mul_le_mul_of_nonneg_left (weight_lower u) (le_trans (by positivity) hs.le))

private theorem signed_product (w : ℂ) (hw : 1 < w.re) (n : ℤ) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-w)) ^ n)
      ((riemannZeta w ^ n)⁻¹) := by
  have h := (riemannZeta_eulerProduct_hasProd hw).inv₀
    (riemannZeta_ne_zero_of_one_lt_re hw)
  simp only [inv_inv, HasProd] at h
  have ht := h.zpow₀ n (Or.inl (inv_ne_zero (riemannZeta_ne_zero_of_one_lt_re hw)))
  simpa only [HasProd, Finset.prod_zpow, inv_zpow] using ht

/-- The identity on the original domain holds for every choice of integer powers. -/
theorem golden_germ_factorization (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ)
    (s : ℂ) (hs : 1 / Real.goldenRatio ^ 2 < s.re) :
    ∏' p : Nat.Primes, germLocalFactor s p =
      (∏ u, riemannZeta ((modeWeight u : ℂ) * s) ^ c u) *
        ∏' p : Nat.Primes, goldenCorrected M N c p s := by
  let Z (u : FunctionMode (Fin M) N) := riemannZeta ((modeWeight u : ℂ) * s) ^ c u
  have hn : (∏ u, Z u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    zpow_ne_zero _ (riemannZeta_ne_zero_of_one_lt_re (mode_domain u s hs))
  have hc : HasProd (fun p : Nat.Primes => ∏ u : FunctionMode (Fin M) N,
      (1 - monomialValue u.val (point (fun j => o5Beta (j.val + 1)) p s)) ^ c u)
      ((∏ u, Z u)⁻¹) := by
    rw [← Finset.prod_inv_distrib]
    refine hasProd_prod (f := fun (u : FunctionMode (Fin M) N) (p : Nat.Primes) =>
      (1 - monomialValue u.val
        (point (fun j => o5Beta (j.val + 1)) p s)) ^ c u) ?_
    intro u _
    simp_rw [mode_value, neg_mul, mul_comm s]
    exact signed_product _ (mode_domain u s hs) (c u)
  have hk : (∏' p, goldenCorrected M N c p s) =
      (∏' p : Nat.Primes, germLocalFactor s p) * (∏ u, Z u)⁻¹ :=
    ((germLocalFactor_multipliable s hs).hasProd.mul hc).tprod_eq
  rw [hk, mul_left_comm]
  change _ = _ * ((∏ u, Z u) * (∏ u, Z u)⁻¹)
  rw [mul_inv_cancel₀ hn, mul_one]

private theorem zeta_meromorphic (z : ℂ) : MeromorphicAt riemannZeta z := by
  by_cases h : z = 1
  · subst z
    have ha : AnalyticAt ℂ (fun w : ℂ => w - 1) 1 := analyticAt_id.sub analyticAt_const
    apply (ha.meromorphicAt.inv.mul (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt).congr
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (riemannZeta_eq_inv_sub_mul hw).symm
  exact (analyticOn_riemannZeta z h).meromorphicAt

private theorem finite_meromorphic (c : FunctionMode (Fin M) N → ℤ) :
    Meromorphic (fun s : ℂ => ∏ u, riemannZeta ((modeWeight u : ℂ) * s) ^ c u) := by
  intro z
  refine MeromorphicAt.fun_prod (F := fun u s =>
    riemannZeta ((modeWeight u : ℂ) * s) ^ c u) ?_
  intro u _
  have ha : AnalyticAt ℂ (fun s : ℂ => (modeWeight u : ℂ) * s) z :=
    analyticAt_const.mul analyticAt_id
  exact ((zeta_meromorphic _).comp_analyticAt ha).zpow (c u)

private abbrev half (a : ℝ) := {s : ℂ | a < s.re}

private abbrev abscissa := 1 / Real.goldenRatio ^ 2

private abbrev germ (s : ℂ) := ∏' p : Nat.Primes, germLocalFactor s p

private theorem half_open (a : ℝ) : IsOpen (half a) :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem local_extension (ε : ℝ) (he : 0 < ε) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F (half ε) ∧ Set.EqOn F germ (half abscissa) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * Real.goldenRatio ^ 2))
  have hm : 2 ≤ ε * o5Beta (M + 1) := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hM.le.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (o5_beta_succ_ge_golden_sq_add M))
  have hn : 2 ≤ (N + 1 : ℝ) * ε * Real.goldenRatio ^ 2 := by
    rw [mul_assoc, ← div_le_iff₀ (by positivity : 0 < ε * Real.goldenRatio ^ 2)]
    exact hN.le.trans (le_add_of_nonneg_right one_pos.le)
  obtain ⟨c, hc⟩ := golden_corrected_product M N
  obtain ⟨_, _, _, ha⟩ := hc ε hm hn
  let f := fun s : ℂ => (∏ u, riemannZeta ((modeWeight u : ℂ) * s) ^ c u) *
    ∏' p, goldenCorrected M N c p s
  have hf : MeromorphicOn f (half ε) :=
    fun z hz => (finite_meromorphic c z).mul (ha z hz).meromorphicAt
  have heq : Set.EqOn f germ (half abscissa) :=
    fun s hs => (golden_germ_factorization M N c s hs).symm
  refine ⟨toMeromorphicNFOn f (half ε), meromorphicNFOn_toMeromorphicNFOn _ _, ?_⟩
  intro s hs
  by_cases hu : s ∈ half ε
  · have hevent : f =ᶠ[𝓝 s] germ :=
      ((half_open abscissa).eventually_mem hs).mono fun _ h => heq h
    have hf' : MeromorphicNFAt f s :=
      (meromorphicNFAt_congr hevent).mpr (germProduct_analyticOnNhd s hs).meromorphicNFAt
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf hu, toMeromorphicNFAt_eq_self.mpr hf']
    exact heq hs
  exact (toMeromorphicNFOn_eq_self_on_compl hf hu).trans (heq hs)

private theorem unique_on_half {a : ℝ} {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f (half a)) (hg : MeromorphicNFOn g (half a))
    (ef : Set.EqOn f germ (half abscissa)) (eg : Set.EqOn g germ (half abscissa)) :
    Set.EqOn f g (half a) := by
  let b := max a abscissa
  have hb : (half b).Nonempty :=
    ⟨((b + 1 : ℝ) : ℂ), by simp [half]⟩
  refine meromorphic_continuation_unique (half_open a)
    (convex_halfSpace_re_gt a).isPreconnected (half_open b) hb
    (fun z h => lt_of_le_of_lt (le_max_left a abscissa) (show b < z.re from h)) hf hg ?_
  intro s hs
  have h : s ∈ half abscissa :=
    lt_of_le_of_lt (le_max_right a abscissa) (show b < s.re from hs)
  exact (ef h).trans (eg h).symm

/-- The continuation is unique on the open right half-plane in meromorphic normal form. -/
theorem golden_germ_continuation :
    ∃ Zqc : ℂ → ℂ, MeromorphicOn Zqc {s : ℂ | 0 < s.re} ∧
      MeromorphicNFOn Zqc {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 1 / Real.goldenRatio ^ 2 < s.re →
        Zqc s = ∏' p : Nat.Primes, germLocalFactor s p) ∧
      ∀ W : ℂ → ℂ, MeromorphicNFOn W {s : ℂ | 0 < s.re} →
        (∀ s : ℂ, 1 / Real.goldenRatio ^ 2 < s.re →
          W s = ∏' p : Nat.Primes, germLocalFactor s p) →
        Set.EqOn W Zqc {s : ℂ | 0 < s.re} := by
  choose F hF heq using fun e : Set.Ioi (0 : ℝ) => local_extension e.val e.property
  have overlap (a b : Set.Ioi (0 : ℝ)) :
      Set.EqOn (F a) (F b) (half (max a.val b.val)) :=
    unique_on_half (a := max a.val b.val)
      (fun z h => hF a (lt_of_le_of_lt (le_max_left a.val b.val)
        (show max a.val b.val < z.re from h)))
      (fun z h => hF b (lt_of_le_of_lt (le_max_right a.val b.val)
        (show max a.val b.val < z.re from h))) (heq a) (heq b)
  let cut (s : ℂ) (hs : 0 < s.re) : Set.Ioi (0 : ℝ) := ⟨s.re / 2, half_pos hs⟩
  let Z := fun s : ℂ => if hs : 0 < s.re then F (cut s hs) s else 0
  have local_eq (a : Set.Ioi (0 : ℝ)) : Set.EqOn Z (F a) (half a.val) := by
    intro s hs
    have h : 0 < s.re := lt_trans a.property hs
    simpa only [Z, dite_eq_left h] using
      overlap (cut s h) a (show s ∈ half (max (cut s h).val a.val) from
        max_lt (half_lt_self h) hs)
  have hn : MeromorphicNFOn Z (half 0) := by
    intro s hs
    change 0 < s.re at hs
    let a := cut s hs
    have ha : s ∈ half a.val := show s.re / 2 < s.re from half_lt_self hs
    have h : Z =ᶠ[𝓝 s] F a := ((half_open a.val).eventually_mem ha).mono
      fun _ h => local_eq a h
    exact (meromorphicNFAt_congr h).mpr (hF a ha)
  have hg : Set.EqOn Z germ (half abscissa) := by
    intro s hs
    have h : 0 < s.re := lt_trans (by unfold abscissa; positivity : 0 < abscissa) hs
    exact (local_eq (cut s h) (show s ∈ half (cut s h).val from half_lt_self h)).trans
      (heq (cut s h) hs)
  exact ⟨Z, hn.meromorphicOn, hn, fun s hs => hg (show s ∈ half abscissa from hs),
    fun _ hw ew => unique_on_half hw hn (fun s hs => ew s hs) hg⟩

#print axioms golden_germ_factorization
#print axioms golden_germ_continuation

example : ∃ Z : ℂ → ℂ, MeromorphicNFOn Z {s : ℂ | 0 < s.re} ∧ Z 1 ≠ 0 := by
  obtain ⟨Z, _, hn, he, _⟩ := golden_germ_continuation
  have hs : 1 / Real.goldenRatio ^ 2 < (1 : ℂ).re := by
    rw [Complex.one_re, div_lt_iff₀ (by positivity), one_mul, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  refine ⟨Z, hn, ?_⟩
  rw [he 1 hs]
  exact GermProductNonvanishing.germ_product_ne_zero_of_re_ge 1 (by simp)

example (s : ℂ) : (∏' p : Nat.Primes, germLocalFactor s p) =
    ∏' p : ℕ, if p.Prime then ∑' v : ℕ, (p : ℂ) ^ (-s * (o5Beta v : ℂ)) else 1 := by
  refine (tprod_subtype {p : ℕ | p.Prime} (germLocalFactor s)).trans ?_
  refine tprod_congr fun p => ?_
  by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp, germLocalFactor]

end D5.S3.Analytic.EulerGerm.GoldenGermContinuation
