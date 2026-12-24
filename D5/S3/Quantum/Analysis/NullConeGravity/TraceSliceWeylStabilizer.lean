/- GID: D5/S3/Quantum/Analysis/NullConeGravity/TraceSliceWeylStabilizer
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/TraceSliceWeylStabilizer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Universal Weyl restriction selects even generators in the trace coordinates. -/

module

public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {K σ ι : Type*} [Field K]

private noncomputable def translate (v : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j => X j + C (v j))

private noncomputable def reverse (σ : Type*) (K : Type*) [Field K] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (fun j => -X j)

private lemma translate_inverse (v : σ → K) (p : MvPolynomial σ K) :
    translate v (translate (-v) p) = p := by
  have h : (translate v).comp (translate (-v)) = AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate]
  exact DFunLike.congr_fun h p

private lemma eval_translate (v x : σ → K) (p : MvPolynomial σ K) :
    eval x (translate v p) = eval (x + v) p := by
  have h : (aeval x).comp (translate v) = aeval (x + v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate]
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun h p

private lemma eval_reverse (x : σ → K) (p : MvPolynomial σ K) :
    eval x (reverse σ K p) = eval (-x) p := by
  have h : (aeval x).comp (reverse σ K) = aeval (-x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [reverse]
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun h p

private lemma reverse_monomial (a : σ →₀ ℕ) (c : K) :
    reverse σ K (monomial a c) = monomial a (((-1 : K) ^ a.degree) * c) := by
  classical
  simp only [reverse, aeval_monomial]
  change C c * (a.prod fun i k => (-X i : MvPolynomial σ K) ^ k) = _
  have hneg (i : σ) : (-X i : MvPolynomial σ K) = (-1) * X i := by simp
  simp only [hneg, mul_pow, Finsupp.prod_mul]
  have h : (a.prod fun _ n => (-1 : MvPolynomial σ K) ^ n) =
      (-1 : MvPolynomial σ K) ^ a.degree := by
    simp [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
  rw [h, ← map_one C, ← map_neg C, ← map_pow C, ← mul_assoc, ← map_mul, mul_comm c,
    monomial_eq]

private lemma coeff_reverse (p : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (reverse σ K p).coeff a = (-1 : K) ^ a.degree * p.coeff a := by
  classical
  conv_lhs =>
    rw [p.as_sum, map_sum, coeff_sum]
  simp only [reverse_monomial, coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro ha
    simp [notMem_support_iff.mp ha]

variable [CharZero K]

private lemma reverse_fixed_iff (p : MvPolynomial σ K) :
    reverse σ K p = p ↔ ∀ a : σ →₀ ℕ, Odd a.degree → p.coeff a = 0 := by
  constructor
  · intro h a ha
    have hc := congrArg (fun w : MvPolynomial σ K => w.coeff a) h
    rw [coeff_reverse, ha.neg_one_pow, neg_one_mul] at hc
    linear_combination -(1 / 2 : K) * hc
  · intro h
    ext a
    rw [coeff_reverse]
    rcases Nat.even_or_odd a.degree with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [h a ho, mul_zero]

private lemma center_odd_iff (p : MvPolynomial σ K) (v : σ → K) :
    (∀ a : σ →₀ ℕ, Odd a.degree → (translate v p).coeff a = 0) ↔
      ∀ x : σ → K, eval (v + v - x) p = eval x p := by
  rw [← reverse_fixed_iff]
  constructor
  · intro h x
    have hval := congrArg (eval (x - v)) h
    rw [eval_reverse, eval_translate, eval_translate] at hval
    have ha : -(x - v) + v = v + v - x := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    have hb : x - v + v = x := sub_add_cancel x v
    rwa [ha, hb] at hval
  · intro h
    let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    apply MvPolynomial.funext
    intro x
    rw [eval_reverse, eval_translate, eval_translate]
    have ha : -x + v = v + v - (x + v) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    rw [ha]
    exact h (x + v)

private noncomputable def partner :
    ((ι ⊕ ι) →₀ ℕ) ≃+ ((ι ⊕ ι) →₀ ℕ) :=
  Finsupp.domCongr (Equiv.sumComm ι ι)

private def orientation (K : Type*) [Field K] : ι ⊕ ι → K
  | Sum.inl _ => 1
  | Sum.inr _ => -1

private noncomputable def weylWeight (hbar : K) (a : (ι ⊕ ι) →₀ ℕ) : K :=
  (-1) ^ ((a.degree - 1) / 2) * (hbar / 2) ^ (a.degree - 1) *
    a.prod (fun i n => (n.factorial : K) * (orientation K i) ^ n)

private lemma weylWeight_ne_zero {hbar : K} (hh : hbar ≠ 0) (a : (ι ⊕ ι) →₀ ℕ) :
    weylWeight hbar a ≠ 0 := by
  unfold weylWeight
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp [hh])))
  apply Finsupp.prod_ne_zero_iff.mpr
  intro i _
  apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero _
  · apply pow_ne_zero
    cases i <;> simp [orientation]

/-- The normalized Weyl bracket evaluated at a center, expressed using centered Taylor coefficients. -/
public noncomputable def weylAt (H : MvPolynomial (ι ⊕ ι) K) (hbar : K)
    (v : ι ⊕ ι → K) (A : MvPolynomial (ι ⊕ ι) K) : K := by
  classical
  exact ∑ a ∈ (translate v H).support with Odd a.degree,
    weylWeight hbar a * (translate v H).coeff a * (translate v A).coeff (partner a)

private lemma universally_zero_iff {hbar : K} (hh : hbar ≠ 0) (v : ι ⊕ ι → K)
    (H : MvPolynomial (ι ⊕ ι) K) :
    (∀ A, weylAt H hbar v A = 0) ↔
      ∀ a : (ι ⊕ ι) →₀ ℕ, Odd a.degree → (translate v H).coeff a = 0 := by
  classical
  constructor
  · intro h a ha
    by_contra hne
    have hmem : a ∈ (translate v H).support.filter (fun a => Odd a.degree) :=
      Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, ha⟩
    have hz := h (translate (-v) (monomial (partner a) 1))
    unfold weylAt at hz
    rw [translate_inverse] at hz
    rw [Finset.sum_eq_single a] at hz
    · simp [coeff_monomial] at hz
      exact hz.elim (weylWeight_ne_zero hh a) hne
    · intro b _ hb
      have hpartner : partner a ≠ partner b := fun he => hb (partner.injective he).symm
      simp [coeff_monomial, hpartner]
    · exact fun hnot => False.elim (hnot hmem)
  · intro h A
    unfold weylAt
    apply Finset.sum_eq_zero
    intro a ha
    rw [h a (Finset.mem_filter.mp ha).2, mul_zero, zero_mul]

/-- Keep precisely the coordinate components specified by the trace set. -/
public noncomputable def tracePart (trace : Set σ) (x : σ → K) : σ → K := by
  classical
  exact fun i => if i ∈ trace then x i else 0

private lemma reflection_slice_iff (trace : Set σ) (H : MvPolynomial σ K) :
    (∀ v : σ → K, (∀ i ∈ trace, v i = 0) →
      ∀ x, eval (v + v - x) H = eval x H) ↔
    (∀ x, eval (tracePart trace x) H = eval x H) ∧
      ∀ x, eval (-x) H = eval x H := by
  classical
  constructor
  · intro h
    have he (x : σ → K) : eval (-x) H = eval x H := by
      simpa using h 0 (by simp) x
    refine ⟨?_, he⟩
    intro x
    let v : σ → K := fun i => (x i - tracePart trace x i) / 2
    have hv (i : σ) (hi : i ∈ trace) : v i = 0 := by
      simp [v, tracePart, hi]
    have href : v + v - x = -tracePart trace x := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, v]
      ring
    have hx := h v hv x
    rw [href, he] at hx
    exact hx
  · rintro ⟨hp, he⟩ v hv x
    have hproj : tracePart trace (v + v - x) = -tracePart trace x := by
      ext i
      by_cases hi : i ∈ trace
      · simp [tracePart, hi, hv i hi]
      · simp [tracePart, hi]
    rw [← hp (v + v - x), hproj, he, hp]

/-- All Weyl brackets have zero restriction on a coordinate slice exactly when the generator
depends only on the selected trace coordinates and is even there. -/
public theorem trace_slice_weyl_stabilizer (H : MvPolynomial (ι ⊕ ι) ℝ)
    (hbar : ℝ) (hh : hbar ≠ 0) (trace : Set (ι ⊕ ι)) :
    (∀ v : ι ⊕ ι → ℝ, (∀ i ∈ trace, v i = 0) → ∀ A, weylAt H hbar v A = 0) ↔
      (∀ x, eval (tracePart trace x) H = eval x H) ∧
        ∀ x, eval (-x) H = eval x H := by
  simp only [universally_zero_iff hh, center_odd_iff]
  exact reflection_slice_iff trace H

end D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer
