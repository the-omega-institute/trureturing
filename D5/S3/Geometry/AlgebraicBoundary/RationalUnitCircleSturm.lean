/- GID: D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm
   generality: G
   mirror-B: D5/B/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational half-angle norm and Sturm variations detect complex unit-circle roots. -/

module

public import D5.S3.Geometry.AlgebraicBoundary.TauCeti.Algebra.Polynomial.Sturm.Infinity
public import D5.S3.Geometry.AlgebraicBoundary.TauCeti.FieldTheory.IsRealClosed.Real
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A rational Sturm test for complex unit-circle roots -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace D5.S3.Geometry.AlgebraicBoundary.RationalUnitCircleSturm

noncomputable section

/-- The denominator-cleared polynomial for the half-angle substitution. -/
def halfAnglePolynomial (P : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    C (P.coeff k) * (1 + X) ^ k * (1 - X) ^ (P.natDegree - k)

/-- The even-degree terms of the evaluation at an imaginary argument. -/
def evenPart (L : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (L.natDegree + 1),
    if k % 2 = 0 then C (L.coeff k * (-1) ^ (k / 2)) * X ^ k else 0

/-- The odd-degree terms of the evaluation at an imaginary argument, with the factor `I`
removed. -/
def oddPart (L : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (L.natDegree + 1),
    if k % 2 = 0 then 0 else C (L.coeff k * (-1) ^ (k / 2)) * X ^ k

/-- The squared modulus of the denominator-cleared evaluation on the imaginary axis. -/
def halfAngleNorm (P : ℚ[X]) : ℚ[X] :=
  evenPart (halfAnglePolynomial P) ^ 2 + oddPart (halfAnglePolynomial P) ^ 2

private theorem eval_halfAnglePolynomial (P : ℚ[X]) (x : ℂ) (hx : 1 - x ≠ 0) :
    (halfAnglePolynomial P).eval₂ (Rat.castHom ℂ) x =
      P.eval₂ (Rat.castHom ℂ) ((1 + x) / (1 - x)) * (1 - x) ^ P.natDegree := by
  rw [halfAnglePolynomial, eval₂_eq_sum_range' (Rat.castHom ℂ) (Nat.lt_succ_self P.natDegree)]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C,
    eval₂_pow, eval₂_add, eval₂_sub, eval₂_one, eval₂_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hd : (1 - x) ^ P.natDegree = (1 - x) ^ k * (1 - x) ^ (P.natDegree - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkd]
  calc
    _ = (Rat.castHom ℂ) (P.coeff k) *
        (((1 + x) ^ k / (1 - x) ^ k) * (1 - x) ^ k) * (1 - x) ^ (P.natDegree - k) := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hx)]
    _ = _ := by rw [hd, div_pow]; ring

private theorem imaginary_pow (t : ℝ) (k : ℕ) :
    ((t : ℂ) * Complex.I) ^ k =
      ((t ^ k * (-1) ^ (k / 2) : ℝ) : ℂ) * Complex.I ^ (k % 2) := by
  have hi : Complex.I ^ k = Complex.I ^ (k % 2) * (-1) ^ (k / 2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul, Complex.I_sq]
  rw [mul_pow, hi]
  push_cast
  ring

private theorem imaginary_eval (L : ℚ[X]) (t : ℝ) :
    L.eval₂ (Rat.castHom ℂ) ((t : ℂ) * Complex.I) =
      Complex.ofReal ((evenPart L).eval₂ (Rat.castHom ℝ) t) +
        Complex.ofReal ((oddPart L).eval₂ (Rat.castHom ℝ) t) * Complex.I := by
  rw [evenPart, oddPart, eval₂_eq_sum_range' (Rat.castHom ℂ) (Nat.lt_succ_self L.natDegree)]
  simp only [eval₂_finsetSum,
    Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [imaginary_pow]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;>
    simp [h, Complex.ofReal_mul, Complex.ofReal_pow, eval₂_pow] <;> ring

private theorem eval_halfAngleNorm (P : ℚ[X]) (t : ℝ) :
    (halfAngleNorm P).eval₂ (Rat.castHom ℝ) t =
      Complex.normSq ((halfAnglePolynomial P).eval₂ (Rat.castHom ℂ) ((t : ℂ) * Complex.I)) := by
  rw [imaginary_eval, Complex.normSq_apply]
  simp [halfAngleNorm, eval₂_add, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, pow_two]

private theorem one_sub_imaginary_ne_zero (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re h

private def halfAngle (t : ℝ) : ℂ :=
  (1 + Complex.ofReal t * Complex.I) / (1 - Complex.ofReal t * Complex.I)

private theorem norm_halfAngle (t : ℝ) : ‖halfAngle t‖ = 1 := by
  have hn : ‖1 - (t : ℂ) * Complex.I‖ ≠ 0 := by
    simpa using one_sub_imaginary_ne_zero t
  rw [halfAngle, norm_div, div_eq_one_iff_eq hn, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]

private theorem halfAngle_inverse {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ -1) :
    halfAngle (z.im / (1 + z.re)) = z := by
  have hs := Complex.sq_norm z
  rw [hz, one_pow, Complex.normSq_apply] at hs
  have hd : 1 + z.re ≠ 0 := by
    intro h
    have hr : z.re = -1 := by linarith
    have hi : z.im = 0 := by
      rw [hr] at hs
      nlinarith
    exact hne (Complex.ext (by simpa using hr) (by simpa using hi))
  let t := z.im / (1 + z.re)
  change halfAngle t = z
  rw [halfAngle, div_eq_iff (one_sub_imaginary_ne_zero _)]
  apply Complex.ext
  · simp [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    dsimp [t]
    field_simp [hd]
    nlinarith
  · simp [Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    dsimp [t]
    field_simp [hd]
    ring

private theorem eval_halfAngleNorm_eq_zero (P : ℚ[X]) (t : ℝ) :
    (halfAngleNorm P).eval₂ (Rat.castHom ℝ) t = 0 ↔
      P.eval₂ (Rat.castHom ℂ) (halfAngle t) = 0 := by
  have hd := one_sub_imaginary_ne_zero t
  rw [eval_halfAngleNorm, Complex.normSq_eq_zero, eval_halfAnglePolynomial _ _ hd,
    mul_eq_zero, or_iff_left (pow_ne_zero _ hd), halfAngle]

/-- The value at the origin controls whether the Sturm input is nonzero. -/
theorem halfAngleNorm_eval_zero (P : ℚ[X]) : (halfAngleNorm P).eval 0 = P.eval 1 ^ 2 := by
  apply (Rat.castHom ℝ).injective
  rw [map_pow, ← eval₂_at_apply, eval_halfAngleNorm]
  rw [eval_halfAnglePolynomial _ _ (by simp)]
  simp [Complex.normSq_apply, pow_two]

private theorem map_sturmSeq {K E : Type*} [Field K] [DecidableEq K] [Field E] [DecidableEq E]
    (f : K →+* E) (p q : K[X]) :
    (p.sturmSeq q).map (Polynomial.map f) = (p.map f).sturmSeq (q.map f) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons hp, sturmSeq_cons (Polynomial.map_ne_zero hp), List.map_cons, ih,
      map_mod, Polynomial.map_neg]

private theorem sign_ratCast (x : ℚ) : SignType.sign (x : ℝ) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg (by exact_mod_cast h), sign_neg h]
  · simp
  · rw [sign_pos (by exact_mod_cast h), sign_pos h]

open TauCeti.Sturm in
private theorem sturm_eq_iff_no_real_root (p : ℚ[X]) (hp : p ≠ 0) :
    signVariationsAtBot (p.sturmSeq p.derivative) =
      signVariationsAtTop (p.sturmSeq p.derivative) ↔
      ∀ t : ℝ, p.eval₂ (Rat.castHom ℝ) t ≠ 0 := by
  classical
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let q : ℝ[X] := p.map f
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  have hseq : q.sturmSeq q.derivative = (p.sturmSeq p.derivative).map (Polynomial.map f) := by
    rw [map_sturmSeq]
    simp [q, derivative_map]
  have htop : signVariationsAtTop (q.sturmSeq q.derivative) =
      signVariationsAtTop (p.sturmSeq p.derivative) := by
    rw [hseq, signVariationsAtTop_def, signVariationsAtTop_def, List.map_map]
    simp only [Function.comp_def, leadingCoeff_map]
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left (fun x _ => sign_ratCast _)
  have hbot : signVariationsAtBot (q.sturmSeq q.derivative) =
      signVariationsAtBot (p.sturmSeq p.derivative) := by
    rw [hseq, signVariationsAtBot_def, signVariationsAtBot_def, List.map_map]
    simp only [Function.comp_def, leadingCoeff_map, natDegree_map, ← map_neg, ← map_one f,
      ← map_pow, ← map_mul]
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left (fun x _ => sign_ratCast _)
  have hc := sum_sign_sturmSeq_univ q (1 : ℝ[X])
  simp only [one_mul, eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul,
    mul_one, htop, hbot] at hc
  constructor
  · intro h t ht
    have hm : t ∈ q.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hq).mpr (by simpa [q, f, IsRoot, eval_map] using ht))
    have hpos := Finset.card_pos.mpr ⟨t, hm⟩
    rw [h, sub_self] at hc
    omega
  · intro h
    have he : q.roots.toFinset = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hr := (mem_roots hq).mp (Multiset.mem_toFinset.mp ht)
      exact h t (by simpa [q, f, IsRoot, eval_map] using hr)
    rw [he, Finset.card_empty] at hc
    omega

/-- Absence of complex unit-circle roots is certified by evaluation at `-1` and the
rational leading-sign variations of the signed remainder chain at both infinities. -/
theorem unitCircle_root_free_iff (P : ℚ[X]) (hP : P.eval 1 ≠ 0) :
    (∀ z : ℂ, ‖z‖ = 1 → P.eval₂ (Rat.castHom ℂ) z ≠ 0) ↔
      P.eval (-1) ≠ 0 ∧
        let H := halfAngleNorm P
        let cs := H.sturmSeq H.derivative
        List.signVariations (cs.map (fun p => p.leadingCoeff * (-1) ^ p.natDegree)) =
          List.signVariations (cs.map Polynomial.leadingCoeff) := by
  have hH : halfAngleNorm P ≠ 0 := by
    intro h
    have hv := halfAngleNorm_eval_zero P
    rw [h, eval_zero] at hv
    exact (pow_ne_zero 2 hP) hv.symm
  simp only [← TauCeti.Sturm.signVariationsAtBot_def, ← TauCeti.Sturm.signVariationsAtTop_def]
  rw [sturm_eq_iff_no_real_root (halfAngleNorm P) hH]
  have hminus : P.eval₂ (Rat.castHom ℂ) (-1) = (Rat.castHom ℂ) (P.eval (-1)) := by
    simpa using (eval₂_at_apply (Rat.castHom ℂ) (-1 : ℚ) (p := P))
  constructor
  · intro h
    refine ⟨fun hz => h (-1) (by simp) (by rw [hminus, hz, map_zero]), ?_⟩
    exact fun t ht => h (halfAngle t) (norm_halfAngle t) ((eval_halfAngleNorm_eq_zero P t).mp ht)
  · rintro ⟨hm, ht⟩ z hz hp
    by_cases he : z = -1
    · rw [he, hminus] at hp
      exact hm ((Rat.castHom ℂ).injective (hp.trans (map_zero _).symm))
    · have hi := halfAngle_inverse hz he
      exact ht _ ((eval_halfAngleNorm_eq_zero P _).mpr (hi ▸ hp))

end

end D5.S3.Geometry.AlgebraicBoundary.RationalUnitCircleSturm
