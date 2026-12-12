/- GID: D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.claim; result=D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result; claim=D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.claim
   digest: Gao's strict lower bound fails at one half for a positive integer Hurwitz parameter. -/
import Mathlib.Analysis.Convex.Function
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

open Set Filter Complex
open scoped Topology BigOperators ComplexConjugate

namespace D5.S3.Weil.ZetaAnalytic.GaoHurwitzLowerBoundRefutation

/-- The finite-shift expression for Hurwitz zeta at the positive integer parameter `q = m + 1`. -/
private noncomputable def integerHurwitz (m : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s - ∑ j ∈ Finset.range m, 1 / ((j : ℂ) + 1) ^ s

private theorem integerHurwitz_hasSum (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + ((m : ℂ) + 1)) ^ s)
      (integerHurwitz m s) := by
  have hbase : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have h := Complex.summable_one_div_nat_cpow.mpr hs
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 h).hasSum
  have htail := (hasSum_nat_add_iff' m).2 hbase
  simpa only [Nat.cast_add, add_assoc, integerHurwitz] using htail

private theorem integerHurwitz_holomorphic (m : ℕ) :
    AnalyticOnNhd ℂ (integerHurwitz m) ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  unfold integerHurwitz
  apply (differentiableAt_riemannZeta hs).sub
  apply DifferentiableAt.fun_sum
  intro j _
  apply (differentiableAt_const (1 : ℂ)).div
  · exact differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast (Nat.succ_ne_zero j)))
  · exact Complex.natCast_add_one_cpow_ne_zero j s

private theorem integerHurwitz_unique (m : ℕ) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H ({1}ᶜ : Set ℂ))
    (hseries : ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => 1 / ((n : ℂ) + ((m : ℂ) + 1)) ^ s) (H s)) :
    EqOn H (integerHurwitz m) ({1}ᶜ : Set ℂ) := by
  apply hH.eqOn_of_preconnected_of_eventuallyEq (integerHurwitz_holomorphic m)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := (2 : ℂ)) (by simp)
  have h : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
  filter_upwards [h] with s hs
  exact (hseries s hs).unique (integerHurwitz_hasSum m hs)

private noncomputable def integerF (m : ℕ) (s : ℝ) : ℝ :=
  (integerHurwitz m (s : ℂ) - Complex.digamma (1 - (s : ℂ))).re

private theorem half_term (j : ℕ) :
    1 / ((j : ℂ) + 1) ^ (1 / 2 : ℂ) =
      ((1 / Real.sqrt ((j : ℝ) + 1) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

private theorem integerF_half_shift (m : ℕ) :
    integerF m (1 / 2) =
      integerF 0 (1 / 2) - ∑ j ∈ Finset.range m, 1 / Real.sqrt ((j : ℝ) + 1) := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  unfold integerF integerHurwitz
  simp only [hhalf, Finset.range_zero, Finset.sum_empty, sub_zero, Complex.sub_re,
    Complex.re_sum, half_term, Complex.ofReal_re]
  ring

private theorem sqrt_sum_lower (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ≤ ∑ j ∈ Finset.range (N ^ 2), 1 / Real.sqrt ((j : ℝ) + 1) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    (N : ℝ) = ∑ _j ∈ Finset.range (N ^ 2), (1 / (N : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ j ∈ Finset.range (N ^ 2), 1 / Real.sqrt ((j : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
        have h : j + 1 ≤ N ^ 2 := Finset.mem_range.mp hj
        exact_mod_cast h
      have hroot : Real.sqrt ((j : ℝ) + 1) ≤ (N : ℝ) := by
        rw [← Real.sqrt_sq hNreal.le]
        exact Real.sqrt_le_sqrt hj'
      exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) hroot

private theorem integerF_half_counterexample :
    ∃ N : ℕ, 0 < N ∧ integerF (N ^ 2) (1 / 2) < 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (integerF 0 (1 / 2) - 1 / 2))
  have hNpos : 0 < N := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN)
  have hbig : integerF 0 (1 / 2) - 1 / 2 < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨N, hNpos, ?_⟩
  rw [integerF_half_shift]
  linarith [sqrt_sum_lower N hNpos]

/-- For positive `q`, remove the first `⌈q⌉ - 1` terms of the series at the initial
parameter in `(0, 1]`. -/
private noncomputable def removedTerms (q : ℝ) : ℕ := ⌈q⌉₊ - 1

private noncomputable def initialParameter (q : ℝ) : ℝ := q - (removedTerms q : ℝ)

private theorem initialParameter_spec {q : ℝ} (hq : 0 < q) :
    initialParameter q ∈ Set.Ioc (0 : ℝ) 1 := by
  have hc : 0 < ⌈q⌉₊ := Nat.ceil_pos.mpr hq
  have hm : removedTerms q + 1 = ⌈q⌉₊ := by
    unfold removedTerms
    omega
  have hlt : (removedTerms q : ℝ) < q :=
    Nat.lt_ceil.mp (by omega)
  have hle : q ≤ (removedTerms q : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hm]
    exact Nat.le_ceil q
  unfold initialParameter
  exact ⟨by linarith, by linarith⟩

/-- The classical Hurwitz zeta function for positive real `q`. The normalized parameter
supplies the Mathlib value and the finite correction shifts its series to `q`. The resulting
function has the classical Dirichlet series for `1 < s.re` and is analytic off `s = 1`,
which characterizes its continuation by the identity theorem. -/
private noncomputable def classicalHurwitz (q : ℝ) (s : ℂ) : ℂ :=
  HurwitzZeta.hurwitzZeta (initialParameter q : UnitAddCircle) s -
    ∑ j ∈ Finset.range (removedTerms q), 1 / ((j : ℂ) + (initialParameter q : ℂ)) ^ s

private theorem classicalHurwitz_hasSum {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + (q : ℂ)) ^ s) (classicalHurwitz q s) := by
  have ha := initialParameter_spec hq
  have hbase := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (show initialParameter q ∈ Set.Icc (0 : ℝ) 1 from ⟨ha.1.le, ha.2⟩) hs
  have htail := (hasSum_nat_add_iff' (removedTerms q)).2 hbase
  unfold classicalHurwitz
  convert htail using 1
  ext n
  congr 2
  simp only [Nat.cast_add, initialParameter, Complex.ofReal_sub, Complex.ofReal_natCast]
  ring

private theorem classicalHurwitz_holomorphic {q : ℝ} (hq : 0 < q) :
    AnalyticOnNhd ℂ (classicalHurwitz q) ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  unfold classicalHurwitz
  apply (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub
  apply DifferentiableAt.fun_sum
  intro j _
  have ha := (initialParameter_spec hq).1
  have hpos : 0 < (j : ℝ) + initialParameter q := by positivity
  have hne : (j : ℂ) + (initialParameter q : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  apply (differentiableAt_const (1 : ℂ)).div
  · exact differentiableAt_id.const_cpow (Or.inl hne)
  · exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hne))

private theorem classicalHurwitz_integer (m : ℕ) :
    EqOn (classicalHurwitz ((m : ℝ) + 1)) (integerHurwitz m) ({1}ᶜ : Set ℂ) := by
  have hq : 0 < (m : ℝ) + 1 := by positivity
  apply integerHurwitz_unique m _ (classicalHurwitz_holomorphic hq)
  intro s hs
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    classicalHurwitz_hasSum hq hs

/-- The real-valued difference of Hurwitz zeta and digamma on the real interval. Complex
conjugation fixes both values there. -/
private noncomputable def classicalF (q : ℝ) (s : ℝ) : ℝ :=
  (classicalHurwitz q (s : ℂ) - Complex.digamma (1 - (s : ℂ))).re

private theorem classicalF_integer (m : ℕ) {s : ℝ} (hs : s ≠ 1) :
    classicalF ((m : ℝ) + 1) s = integerF m s := by
  unfold classicalF integerF
  rw [classicalHurwitz_integer m (show (s : ℂ) ∈ ({1}ᶜ : Set ℂ) from by
    simpa using hs)]

/-- The universal printed conjunction. The value at zero uses the defining expression
extended to zero. The endpoint at one is a finite left limit. Optimality of its affine
chord is pointwise among all affine upper bounds on the open interval. -/
def claim : Prop :=
  ∀ q : ℝ, 0 < q →
    StrictConvexOn ℝ (Set.Ioo 0 1) (classicalF q) ∧
    StrictMonoOn (classicalF q) (Set.Ioo 0 1) ∧
    ∃ L : ℝ, Tendsto (classicalF q) (𝓝[<] (1 : ℝ)) (𝓝 L) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        s < classicalF q s ∧ classicalF q s < classicalF q 0 + (L - classicalF q 0) * s) ∧
      (∀ a b : ℝ, (∀ s ∈ Set.Ioo (0 : ℝ) 1, classicalF q s ≤ a + b * s) →
        ∀ s ∈ Set.Ioo (0 : ℝ) 1, classicalF q 0 + (L - classicalF q 0) * s ≤ a + b * s)

private theorem classicalF_half_counterexample :
    ∃ N : ℕ, 0 < N ∧ classicalF (((N ^ 2 : ℕ) : ℝ) + 1) (1 / 2) < 1 / 2 := by
  obtain ⟨N, hN, hlt⟩ := integerF_half_counterexample
  refine ⟨N, hN, ?_⟩
  rw [classicalF_integer (N ^ 2) (by norm_num)]
  exact hlt

/-- A positive integer parameter of the form `1 + N^2` violates the lower bound at `s = 1/2`. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨N, _, hN⟩ := classicalF_half_counterexample
  obtain ⟨_, _, L, _, hb, _⟩ := h (((N ^ 2 : ℕ) : ℝ) + 1) (by positivity)
  exact (not_lt_of_ge hN.le) (hb (1 / 2) (by constructor <;> norm_num)).1

end D5.S3.Weil.ZetaAnalytic.GaoHurwitzLowerBoundRefutation
