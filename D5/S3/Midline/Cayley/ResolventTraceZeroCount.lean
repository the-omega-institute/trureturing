/- GID: D5/S3/Midline/Cayley/ResolventTraceZeroCount
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/ResolventTraceZeroCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A degree-uniform stationary-ratio bound gives finite resolvent-trace identification. -/

module

public import OmegaBuild.Commands
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.Polynomial.Degree.Monomial
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

/-!
# Finite resolvent sampling

A Rolle induction bounds stationary points of a polynomial ratio and
recovers a polynomial from its leading coefficients and sampled logarithmic derivatives.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open Polynomial Set

noncomputable section

namespace D5.S3.Midline.Cayley.ResolventTraceZeroCount

private theorem auxiliary_derivative (H P : ℝ[X]) (x : ℝ)
    (hx : P.derivative.eval x ≠ 0) :
    HasDerivAt (fun t => H.eval t - P.eval t * H.derivative.eval t / P.derivative.eval t)
      (-(P.eval x *
        (H.derivative.derivative * P.derivative - H.derivative * P.derivative.derivative).eval x) /
          (P.derivative.eval x) ^ 2) x := by
  convert (H.hasDerivAt x).sub
    (((P.hasDerivAt x).mul (H.derivative.hasDerivAt x)).div
      (P.derivative.hasDerivAt x) hx) using 1 <;>
    simp only [eval_sub, eval_mul, Pi.mul_apply] <;> field_simp <;> ring

/-- If the denominator and its derivatives through order `deg H + 1` are
positive on the positive half-line, its ratio with a nonzero polynomial `H`
has at most `deg H` distinct stationary points there. -/
theorem stationary_card_le (H P : ℝ[X]) (s : Finset ℝ) (hH : H ≠ 0)
    (hP : ∀ k ≤ H.natDegree + 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x)
    (hs : ∀ x ∈ s, 0 < x)
    (hzero : ∀ x ∈ s, (H.derivative * P - H * P.derivative).eval x = 0) :
    s.card ≤ H.natDegree := by
  classical
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H P s with
  | h n ih =>
    by_cases hn0 : H.natDegree = 0
    · have he : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hpd : 0 < P.derivative.eval x := by
          simpa using hP 1 (by omega) x (hs x hx)
        have hhc : H.coeff 0 ≠ 0 := by
          intro hc
          apply hH
          rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, hc, C_0]
        have hz := hzero x hx
        rw [Polynomial.derivative_of_natDegree_zero hn0,
          Polynomial.eq_C_of_natDegree_eq_zero hn0] at hz
        simp only [zero_mul, zero_sub, eval_neg, eval_mul, eval_C,
          neg_eq_zero, mul_eq_zero] at hz
        exact hz.elim hhc (ne_of_gt hpd)
      simp [he]
    · have hdH : H.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hn0
      have hdeg : H.derivative.natDegree < H.natDegree :=
        Polynomial.natDegree_derivative_lt hn0
      have hP0 (x : ℝ) (hx : 0 < x) : 0 < P.eval x := by
        simpa using hP 0 (by omega) x hx
      have hP1 (x : ℝ) (hx : 0 < x) : 0 < P.derivative.eval x := by
        simpa using hP 1 (by omega) x hx
      let A : ℝ → ℝ := fun x =>
        H.eval x - P.eval x * H.derivative.eval x / P.derivative.eval x
      have hA (x : ℝ) (hx : x ∈ s) : A x = 0 := by
        dsimp [A]
        apply (sub_eq_zero.mpr ?_)
        apply (eq_div_iff (ne_of_gt (hP1 x (hs x hx)))).mpr
        have hz := hzero x hx
        simp only [eval_sub, eval_mul] at hz
        nlinarith
      have hb (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) (hxy : x < y) :
          ∃ z : ℝ, x < z ∧ z < y ∧
            (H.derivative.derivative * P.derivative -
              H.derivative * P.derivative.derivative).eval z = 0 := by
        have had (t : ℝ) (ht : 0 < t) := auxiliary_derivative H P t (ne_of_gt (hP1 t ht))
        obtain ⟨z, hz, hdz⟩ := exists_hasDerivAt_eq_zero hxy
          (fun t ht => (had t (lt_of_lt_of_le (hs x hx) ht.1)).continuousAt.continuousWithinAt)
          ((hA x hx).trans (hA y hy).symm)
          (fun t ht => had t ((hs x hx).trans ht.1))
        refine ⟨z, hz.1, hz.2, ?_⟩
        have hzpos : 0 < z := (hs x hx).trans hz.1
        have hden : (P.derivative.eval z) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (hP1 z hzpos))
        have hnum := (div_eq_zero_iff).mp hdz
        rcases hnum with hnum | hden0
        · have hm : P.eval z *
              (H.derivative.derivative * P.derivative -
                H.derivative * P.derivative.derivative).eval z = 0 := neg_eq_zero.mp hnum
          exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (hP0 z hzpos))
        · exact (hden hden0).elim
      let pairs := (s.product s).filter (fun xy => xy.1 < xy.2)
      have hp (p : {xy : ℝ × ℝ // xy ∈ pairs}) :
          ∃ z : ℝ, p.val.1 < z ∧ z < p.val.2 ∧
            (H.derivative.derivative * P.derivative -
              H.derivative * P.derivative.derivative).eval z = 0 := by
        have hmem := Finset.mem_filter.mp p.property
        have hpair := Finset.mem_product.mp hmem.1
        exact hb _ hpair.1 _ hpair.2 hmem.2
      let f : {xy : ℝ × ℝ // xy ∈ pairs} → ℝ := fun p => Classical.choose (hp p)
      have hf (p : {xy : ℝ × ℝ // xy ∈ pairs}) := Classical.choose_spec (hp p)
      let t := pairs.attach.image f
      have htpos : ∀ z ∈ t, 0 < z := by
        intro z hz
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
        have hpair := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
        exact (hs _ hpair.1).trans (hf p).1
      have htzero : ∀ z ∈ t,
          (H.derivative.derivative * P.derivative -
            H.derivative * P.derivative.derivative).eval z = 0 := by
        intro z hz
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hf p).2.2
      have hPnext : ∀ k ≤ H.derivative.natDegree + 1, ∀ x : ℝ, 0 < x →
          0 < ((Polynomial.derivative^[k]) P.derivative).eval x := by
        intro k hk x hx
        have hk' : k + 1 ≤ H.natDegree + 1 := by omega
        simpa only [Function.iterate_succ_apply] using hP (k + 1) hk' x hx
      have htcard : t.card ≤ H.derivative.natDegree :=
        ih _ (by omega) H.derivative P.derivative t hdH hPnext htpos htzero rfl
      have hcard : s.card ≤ t.card + 1 := by
        apply Finset.card_le_of_interleaved
        intro x hx y hy hxy _
        have hmem : (x,y) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩
        let p : {xy : ℝ × ℝ // xy ∈ pairs} := ⟨(x,y),hmem⟩
        exact ⟨f p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩,
          (hf p).1, (hf p).2.1⟩
      have hderdeg := Polynomial.natDegree_derivative H
      omega

/-- Equal leading and trace coefficients leave at most degree `n-2` in the
polynomial difference. At least `n-1` positive logarithmic-derivative samples
then recover the entire polynomial. Only the reference polynomial needs
positive derivatives; no sign or root hypothesis is imposed on `Q`. -/
theorem eq_of_log_derivative_samples (P Q : ℝ[X]) (n : ℕ) (s : Finset ℝ)
    (hn : 2 ≤ n) (hPdeg : P.natDegree ≤ n) (hQdeg : Q.natDegree ≤ n)
    (htop : P.coeff n = Q.coeff n) (htrace : P.coeff (n - 1) = Q.coeff (n - 1))
    (hP : ∀ k ≤ n - 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x)
    (hs : ∀ x ∈ s, 0 < x) (hcard : n - 1 ≤ s.card)
    (hread : ∀ x ∈ s, P.derivative.eval x / P.eval x = Q.derivative.eval x / Q.eval x) :
    P = Q := by
  classical
  by_contra hpq
  have hH : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hdeg0 : (Q - P).natDegree ≤ n := (Polynomial.natDegree_sub_le Q P).trans (max_le hQdeg hPdeg)
  have hdeg1 : (Q - P).natDegree ≤ n-1 :=
    Polynomial.natDegree_le_pred hdeg0 (by simp [coeff_sub, htop])
  have hdeg2 : (Q - P).natDegree ≤ n-2 := by
    have h := Polynomial.natDegree_le_pred hdeg1 (by simp [coeff_sub, htrace])
    omega
  have hpositive : ∀ k ≤ (Q - P).natDegree + 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
    intro k hk x hx
    exact hP k (by omega) x hx
  have hzero : ∀ x ∈ s, ((Q - P).derivative * P - (Q - P) * P.derivative).eval x = 0 := by
    intro x hx
    have hp0 : 0 < P.eval x := by simpa using hP 0 (by omega) x (hs x hx)
    have hp1 : 0 < P.derivative.eval x := by simpa using hP 1 (by omega) x (hs x hx)
    have hq0 : Q.eval x ≠ 0 := by
      intro hq
      have hr := hread x hx
      rw [hq, div_zero] at hr
      exact (ne_of_gt (div_pos hp1 hp0)) hr
    have hr := (div_eq_div_iff (ne_of_gt hp0) hq0).mp (hread x hx)
    simp only [derivative_sub, eval_sub, eval_mul]
    nlinarith
  have hbound := stationary_card_le (Q - P) P s hH hpositive hs hzero
  omega

end D5.S3.Midline.Cayley.ResolventTraceZeroCount
