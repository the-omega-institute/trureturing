/- GID: D5/S3/Weil/GoldenCriticalSpectrum/ScalarMirrorDescent
   generality: G
   mirror-B: D5/B/S3/Weil/GoldenCriticalSpectrum/ScalarMirrorDescent
   mirror-E: none(waiver:scalar-mirror-descent)
   anchors: []
   utility: none
   digest: One nonconstant entire scalar probe with a zero forces every entire matrix action descending to conjugate evaluation pairs to be a constant scalar. -/

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.GoldenCriticalSpectrum.ScalarMirrorDescent

open Filter Set
open scoped ComplexConjugate Topology

private theorem entire_eq_of_real {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  have ht : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1))
      atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ?_⟩
    intro n
    simp only [mem_compl_iff, mem_singleton_iff, ne_eq, div_eq_zero_iff]
    norm_num
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ)
  apply ht.frequently
  apply Frequently.of_forall
  intro n
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_natCast] using h (1 / ((n : ℝ) + 1))

/-- A jointly entire function of two complex variables is determined by its
values on the conjugate diagonal. The proof uses the one-variable identity
theorem twice after the invertible change `(x,y) ↦ (x+iy,x-iy)`. -/
private theorem conjugate_diagonal_unique {Q : ℂ × ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hzero : ∀ z : ℂ, Q (z, conj z) = 0) :
    ∀ z w : ℂ, Q (z, w) = 0 := by
  have hreal (y : ℝ) : ∀ x : ℂ,
      Q (x + Complex.I * y, x - Complex.I * y) = 0 := by
    have hd : Differentiable ℂ
        (fun x : ℂ => Q (x + Complex.I * y, x - Complex.I * y)) :=
      hQ.comp (((differentiable_id.add_const _)).prodMk
        (differentiable_id.sub_const _))
    have he := entire_eq_of_real hd (differentiable_const (0 : ℂ)) (by
      intro x
      simpa using hzero ((x : ℂ) + Complex.I * y))
    exact fun x => congrFun he x
  have hall (x : ℂ) : ∀ y : ℂ,
      Q (x + Complex.I * y, x - Complex.I * y) = 0 := by
    have hd : Differentiable ℂ
        (fun y : ℂ => Q (x + Complex.I * y, x - Complex.I * y)) :=
      hQ.comp (((differentiable_id.const_mul _).const_add _).prodMk
        ((differentiable_id.const_mul _).const_sub _))
    have he := entire_eq_of_real hd (differentiable_const (0 : ℂ)) (by
      intro y
      exact hreal y x)
    exact fun y => congrFun he y
  intro z w
  have h := hall ((z + w) / 2) ((z - w) / (2 * Complex.I))
  convert h using 1 <;> congr 1 <;> field_simp <;> ring

/-- Complete classification of entire matrix actions descending through one
nonconstant scalar probe. The only possible defect is a constant divided by
the probe; the equation form retains zeros without introducing a quotient. -/
theorem scalar_mirror_descent_classification
    (F a b c d H : ℂ → ℂ)
    (hF : Differentiable ℂ F) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (hd : Differentiable ℂ d) (hH : Differentiable ℂ H)
    (hnonconstant : ∃ u v : ℂ, F u ≠ F v)
    (hfirst : ∀ z : ℂ, a z * F z + b z * F (conj z) = H z)
    (hsecond : ∀ z : ℂ, c z * F z + d z * F (conj z) = H (conj z)) :
    ∃ lam k : ℂ, ∀ z : ℂ,
      b z = 0 ∧ d z = lam ∧ c z * F z = k ∧
        a z * F z = lam * F z + k ∧ H z = lam * F z + k := by
  have hp : ∀ z w : ℂ, a z * F z + b z * F w = H z := by
    have hQ : Differentiable ℂ (fun p : ℂ × ℂ =>
        a p.1 * F p.1 + b p.1 * F p.2 - H p.1) :=
      (((ha.comp differentiable_fst).mul (hF.comp differentiable_fst)).add
        ((hb.comp differentiable_fst).mul (hF.comp differentiable_snd))).sub
        (hH.comp differentiable_fst)
    have he := conjugate_diagonal_unique hQ (fun z => sub_eq_zero.mpr (hfirst z))
    exact fun z w => sub_eq_zero.mp (he z w)
  have hq : ∀ z w : ℂ, c z * F z + d z * F w = H w := by
    have hQ : Differentiable ℂ (fun p : ℂ × ℂ =>
        c p.1 * F p.1 + d p.1 * F p.2 - H p.2) :=
      (((hc.comp differentiable_fst).mul (hF.comp differentiable_fst)).add
        ((hd.comp differentiable_fst).mul (hF.comp differentiable_snd))).sub
        (hH.comp differentiable_snd)
    have he := conjugate_diagonal_unique hQ (fun z => sub_eq_zero.mpr (hsecond z))
    exact fun z w => sub_eq_zero.mp (he z w)
  obtain ⟨u, v, huv⟩ := hnonconstant
  have hbzero (z : ℂ) : b z = 0 := by
    have he : b z * (F u - F v) = 0 := by linear_combination hp z u - hp z v
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr huv)
  have hdfixed (z : ℂ) : d z = d 0 := by
    have he : (d z - d 0) * (F u - F v) = 0 := by
      linear_combination hq z u - hq z v - hq 0 u + hq 0 v
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr huv))
  refine ⟨d 0, c 0 * F 0, ?_⟩
  intro z
  have hHvalue : H z = d 0 * F z + c 0 * F 0 := by
    linear_combination -(hq 0 z)
  have hcvalue : c z * F z = c 0 * F 0 := by
    have he := hq z 0
    rw [hdfixed z] at he
    linear_combination he - hq 0 0
  have havalue : a z * F z = d 0 * F z + c 0 * F 0 := by
    have he := hp z z
    rw [hbzero z] at he
    linear_combination he + hHvalue
  exact ⟨hbzero z, hdfixed z, hcvalue, havalue, hHvalue⟩

/-- A single zero of the nonconstant probe removes the exceptional defect.
Thus a matrix filter respecting one such scalar evaluation pair is a constant
scalar on the entire two-coordinate space. -/
theorem scalar_mirror_descent_with_zero
    (F a b c d H : ℂ → ℂ)
    (hF : Differentiable ℂ F) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (hd : Differentiable ℂ d) (hH : Differentiable ℂ H)
    (hnonconstant : ∃ u v : ℂ, F u ≠ F v)
    (hzero : ∃ w : ℂ, F w = 0)
    (hfirst : ∀ z : ℂ, a z * F z + b z * F (conj z) = H z)
    (hsecond : ∀ z : ℂ, c z * F z + d z * F (conj z) = H (conj z)) :
    ∃ lam : ℂ, ∀ z : ℂ,
      a z = lam ∧ b z = 0 ∧ c z = 0 ∧ d z = lam ∧ H z = lam * F z := by
  obtain ⟨lam, k, he⟩ := scalar_mirror_descent_classification F a b c d H
    hF ha hb hc hd hH hnonconstant hfirst hsecond
  obtain ⟨w, hw⟩ := hzero
  have hk : k = 0 := by simpa only [hw, mul_zero] using (he w).2.2.1.symm
  have hnotzero : ¬ ∀ z ∈ (univ : Set ℂ), F z = 0 := by
    obtain ⟨u, v, huv⟩ := hnonconstant
    intro hz
    exact huv ((hz u (mem_univ _)).trans (hz v (mem_univ _)).symm)
  have hczero : ∀ z ∈ (univ : Set ℂ), c z = 0 := by
    apply Or.resolve_right _ hnotzero
    exact (hc.differentiableOn.analyticOnNhd isOpen_univ).eq_zero_or_eq_zero_of_mul_eq_zero
      (hF.differentiableOn.analyticOnNhd isOpen_univ)
      (fun z _ => (he z).2.2.1.trans hk) isPreconnected_univ
  have hazero : ∀ z ∈ (univ : Set ℂ), a z - lam = 0 := by
    apply Or.resolve_right _ hnotzero
    apply ((ha.sub_const lam).differentiableOn.analyticOnNhd isOpen_univ).eq_zero_or_eq_zero_of_mul_eq_zero
      (hF.differentiableOn.analyticOnNhd isOpen_univ) _ isPreconnected_univ
    intro z _
    have hv := (he z).2.2.2.1
    rw [hk, add_zero] at hv
    linear_combination hv
  refine ⟨lam, fun z => ?_⟩
  exact ⟨sub_eq_zero.mp (hazero z (mem_univ _)), (he z).1,
    hczero z (mem_univ _), (he z).2.1, by simpa [hk] using (he z).2.2.2.2⟩

#print axioms scalar_mirror_descent_classification
#print axioms scalar_mirror_descent_with_zero

end D5.S3.Weil.GoldenCriticalSpectrum.ScalarMirrorDescent
