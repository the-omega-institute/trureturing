/- GID: D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dimension-independent relative triangular observation-window estimate. -/

import D5.S3.Quantum.Matrix.Jacobi.SeparatedInverseSquareKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FunProp

/-! A triangular probability density on a positive time interval suppresses
spectral interference by the spectral width of the inverse-square kernel. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MeasureTheory
namespace D5.S3.Quantum.Matrix.Jacobi.TriangularSpectralWindow

/-- Positive-time triangular observation of a real energy function. -/
def triangularMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (2 * (T-t) / T^2) * f t

private theorem cosine_response (T ω : ℝ) (hT : 0 < T) :
    triangularMean T (fun t => Real.cos (ω*t)) =
      if ω = 0 then 1 else 2 * (1-Real.cos (ω*T))/(ω*T)^2 := by
  unfold triangularMean
  by_cases hw : ω = 0
  · subst ω
    simp only [zero_mul, Real.cos_zero, mul_one, ite_true]
    have hd (t : ℝ) : HasDerivAt (fun x : ℝ => (2/T^2)*(T*x - x^2/2))
        (2*(T-t)/T^2) t := by
      convert (((hasDerivAt_id t).const_mul T).sub (((hasDerivAt_id t).pow 2).div_const 2)).const_mul (2/T^2) using 1
      · funext x; simp [Pi.pow_apply]
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => 2*(T-t)/T^2).intervalIntegrable _ _)]
    field_simp
    ring
  · rw [ite_eq_right hw]
    have hd (t : ℝ) : HasDerivAt
        (fun x : ℝ => (2/T^2)*((T-x)*Real.sin (ω*x)/ω - Real.cos (ω*x)/ω^2))
        (2*(T-t)/T^2*Real.cos (ω*t)) t := by
      have hs := (Real.hasDerivAt_sin (ω*t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hc := (Real.hasDerivAt_cos (ω*t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hp := (((hasDerivAt_id t).const_sub T).mul hs).div_const ω
      convert (hp.sub (hc.div_const (ω^2))).const_mul (2/T^2) using 1
      · funext x
        rfl
      · change 2*(T-t)/T^2*Real.cos (ω*t) =
          (2/T^2)*(((-1)*Real.sin (ω*t)+(T-t)*(Real.cos (ω*t)*(ω*1)))/ω -
            (-Real.sin (ω*t)*(ω*1))/ω^2)
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => 2*(T-t)/T^2*Real.cos (ω*t)).intervalIntegrable _ _)]
    simp only [sub_self, zero_mul, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_sub]
    field_simp
    ring

private theorem integral_modal_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (freq c : ι → ℝ) (T : ℝ) (hT : 0 < T)
    (hinj : Function.Injective freq) :
    triangularMean T (fun t => ∑ i, ∑ j, c i * c j * Real.cos ((freq i-freq j)*t)) -
        ∑ i, c i^2 =
      2 / T^2 * (∑ i, ∑ j, if i = j then 0 else
        (c i*c j - c i*c j*Real.cos ((freq i-freq j)*T))/(freq i-freq j)^2) := by
  classical
  have hint :
      triangularMean T (fun t => ∑ i, ∑ j, c i * c j * Real.cos ((freq i-freq j)*t)) =
        ∑ i, ∑ j, (c i*c j)*triangularMean T (fun t => Real.cos ((freq i-freq j)*t)) := by
    unfold triangularMean
    simp only [mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        ring
      · intro j _
        exact (by fun_prop : Continuous fun t : ℝ =>
          (2*(T-t)/T^2)*(c i*c j*Real.cos ((freq i-freq j)*t))).intervalIntegrable _ _
    · intro i _
      exact (by fun_prop : Continuous fun t : ℝ =>
        ∑ j, (2*(T-t)/T^2)*(c i*c j*Real.cos ((freq i-freq j)*t))).intervalIntegrable _ _
  rw [hint, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  have hd : (∑ j, if j = i then c i^2 else 0) = c i^2 := by simp
  rw [← hd, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    have hz := cosine_response T 0 hT
    simp at hz
    simp [hz]
    ring
  · have hn := sub_ne_zero.mpr (hinj.ne h)
    rw [cosine_response _ _ hT, ite_eq_right hn, ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp
    ring

private theorem ordered_phase_width (N : ℕ) (freq c : Fin N → ℝ) (T δ : ℝ)
    (hδ : 0 < δ) (hmono : Monotone freq)
    (hgap : ∀ i j, i ≠ j → δ ≤ |freq i-freq j|) :
    |∑ i, ∑ j, if i = j then 0 else
        (c i*c j - c i*c j*Real.cos ((freq i-freq j)*T))/(freq i-freq j)^2| ≤
      Real.pi^2/(2*δ^2) * ∑ i, c i^2 := by
  let f (i : ℕ) : ℝ := if h : i < N then freq ⟨i,h⟩ else 0
  let a (i : ℕ) : ℝ := if h : i < N then c ⟨i,h⟩ else 0
  let d (i : ℕ) := a i * Real.cos (f i*T)
  let e (i : ℕ) := a i * Real.sin (f i*T)
  have hsep (i : ℕ) (hi : i+1 < N) : δ ≤ f (i+1) - f i := by
    have hi' : i < N := by omega
    have hh := hgap ⟨i+1,hi⟩ ⟨i,hi'⟩ (by intro h; have := congrArg Fin.val h; simp at this)
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono (by exact Nat.le_succ i)))] at hh
    simpa [f, hi, hi'] using hh
  have heq : (∑ i ∈ range N, a i^2) =
      (∑ i ∈ range N, d i^2) + ∑ i ∈ range N, e i^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [d,e]
    nlinarith only [congrArg (fun x : ℝ => a i^2*x) (Real.cos_sq_add_sin_sq (f i*T))]
  have h := SeparatedInverseSquareKernel.inverse_square_width N f a d e δ hδ hsep heq
  simp_rw [← Fin.sum_univ_eq_sum_range] at h
  have haf (i : Fin N) : a i = c i := by simp [a,i.isLt]
  have hff (i : Fin N) : f i = freq i := by simp [f,i.isLt]
  simp only [d,e,haf,hff] at h
  convert h using 2
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · have hn : (i:ℕ) ≠ (j:ℕ) := fun hh => hij (Fin.ext hh)
      simp only [ite_eq_right hij, ite_eq_right hn]
      rw [show (freq i-freq j)*T = freq i*T - freq j*T by ring, Real.cos_sub]
      ring

/-- The relative error of the triangular window on a finite separated real modal
spectrum is bounded by π² times the diagonal weight divided by (δT)². -/
theorem triangular_relative_error {ι : Type*} [Fintype ι]
    (freq c : ι → ℝ) (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |freq i-freq j|) :
    |triangularMean T (fun t => ∑ i, ∑ j, c i*c j*Real.cos ((freq i-freq j)*t)) -
        ∑ i, c i^2| ≤ Real.pi^2/(δ*T)^2 * ∑ i, c i^2 := by
  classical
  have hinj : Function.Injective freq := by
    intro i j hij
    by_contra hn
    have h := hgap i j hn
    rw [hij, sub_self, abs_zero] at h
    linarith
  let S := univ.image freq
  have hcard : S.card = Fintype.card ι := by
    simp [S, card_image_of_injective _ hinj]
  let vf : ι → S := fun i => ⟨freq i, mem_image.mpr ⟨i, mem_univ _,rfl⟩⟩
  have hb : Function.Bijective vf := by
    constructor
    · intro i j h
      exact hinj (congrArg Subtype.val h)
    · intro v
      obtain ⟨i,_,hi⟩ := mem_image.mp v.property
      exact ⟨i, Subtype.ext hi⟩
  let E : ι ≃ S := Equiv.ofBijective vf hb
  let P := S.orderIsoOfFin hcard
  let R : Fin (Fintype.card ι) ≃ ι := P.toEquiv.trans E.symm
  have hR (i : Fin (Fintype.card ι)) : freq (R i) = (P i : ℝ) := by
    exact congrArg Subtype.val (E.apply_symm_apply (P i))
  have hm : Monotone (freq ∘ R) := by
    intro i j hij
    change freq (R i) ≤ freq (R j)
    rw [hR,hR]
    exact P.monotone hij
  have hw := ordered_phase_width (Fintype.card ι) (freq ∘ R) (c ∘ R) T δ hδ hm
    (fun i j hij => hgap (R i) (R j) (R.injective.ne hij))
  have hsum :
      (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        if i = j then 0 else ((c ∘ R) i*(c ∘ R) j -
          (c ∘ R) i*(c ∘ R) j*Real.cos (((freq ∘ R) i-(freq ∘ R) j)*T)) /
          ((freq ∘ R) i-(freq ∘ R) j)^2) =
      ∑ i, ∑ j, if i = j then 0 else
        (c i*c j - c i*c j*Real.cos ((freq i-freq j)*T))/(freq i-freq j)^2 := by
    simp only [Function.comp_apply]
    simp_rw [← R.injective.eq_iff]
    -- transport the two finite sums along the spectral ordering equivalence
    calc
      _ = ∑ i : Fin (Fintype.card ι), ∑ j : ι, if R i = j then 0 else
          (c (R i)*c j - c (R i)*c j*Real.cos ((freq (R i)-freq j)*T))/(freq (R i)-freq j)^2 := by
        apply sum_congr rfl
        intro i _
        exact R.sum_comp (fun j : ι => if R i = j then (0 : ℝ) else
          (c (R i)*c j - c (R i)*c j*Real.cos ((freq (R i)-freq j)*T))/(freq (R i)-freq j)^2)
      _ = _ := R.sum_comp (fun i : ι => ∑ j : ι, if i = j then (0 : ℝ) else
          (c i*c j - c i*c j*Real.cos ((freq i-freq j)*T))/(freq i-freq j)^2)
  rw [hsum, show (∑ i : Fin (Fintype.card ι), (c ∘ R) i^2) = ∑ i, c i^2 from R.sum_comp (fun i : ι => c i^2)] at hw
  rw [integral_modal_sum freq c T hT hinj, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/T^2)]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by
    rw [mul_pow]
    ring)


/-- Every smaller universal coefficient fails, already on an even number
of equally spaced real frequencies with alternating real coefficients and T = π. -/
theorem triangular_coefficient_sharp (C : ℝ) (hC : C < Real.pi^2) :
    ∃ m : ℕ, 0 < m ∧
      let freq (i : Fin (2*m)) : ℝ := i.val
      let c (i : Fin (2*m)) : ℝ := (-1)^i.val
      C * (∑ i, c i^2) <
        Real.pi^2 * |triangularMean Real.pi
          (fun t => ∑ i, ∑ j, c i*c j*Real.cos ((freq i-freq j)*t)) - ∑ i, c i^2| := by
  classical
  open Filter in
  have hlim := SeparatedInverseSquareKernel.odd_reciprocal_squares.tendsto_sum_nat
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_const_lt (show C/8 < Real.pi^2/8 by linarith))
  let S := ∑ k ∈ range K, (1 : ℝ)/(2*(k:ℝ)+1)^2
  have hS : C < 8*S := by
    have h := hK K le_rfl
    dsimp [S]
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((K:ℝ)*C/(8*S-C)))
  have hmpos : 0 < m := by
    have h : (0 : ℝ) < m := (le_max_left _ _).trans_lt hm
    exact_mod_cast h
  have hlarge : (K:ℝ)*C < (m:ℝ)*(8*S-C) := by
    exact (div_lt_iff₀ (sub_pos.mpr hS)).mp ((le_max_right _ _).trans_lt hm)
  let N := 2*(m+K)
  refine ⟨m+K, by omega, ?_⟩
  dsimp only
  let f (i : Fin N) : ℝ := i.val
  let c (i : Fin N) : ℝ := (-1)^i.val
  have hsq (i : ℕ) : ((-1 : ℝ)^i)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hcos (i j : ℕ) : Real.cos (((i:ℝ)-(j:ℝ))*Real.pi) = (-1)^i * (-1)^j := by
    rw [sub_mul, Real.cos_sub, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
    ring
  let G (i j : ℕ) : ℝ :=
    if i = j then 0 else (1 - Real.cos (((i:ℝ)-(j:ℝ))*Real.pi))/((i:ℝ)-(j:ℝ))^2
  have hGnonneg (i j : ℕ) : 0 ≤ G i j := by
    unfold G
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hGsym (i j : ℕ) : G i j = G j i := by
    by_cases h : i=j
    · simp [h]
    · simp only [G, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [show ((j:ℝ)-(i:ℝ))*Real.pi = -(((i:ℝ)-(j:ℝ))*Real.pi) by ring,
        Real.cos_neg, show (j:ℝ)-(i:ℝ) = -((i:ℝ)-(j:ℝ)) by ring, neg_sq]
  let B (i j : ℕ) := if i < j then G i j else 0
  have hB (i j : ℕ) : 0 ≤ B i j := by
    unfold B; split_ifs
    · exact hGnonneg _ _
    · exact le_rfl
  have hsplit (i j : ℕ) : G i j = B i j + B j i := by
    rcases lt_trichotomy i j with hij | h | hji
    · simp [B, hij, not_lt.mpr hij.le]
    · subst j; simp [G, B]
    · simp [B, hji, not_lt.mpr hji.le, hGsym i j]
  have hsumG : (∑ i ∈ range N, ∑ j ∈ range N, G i j) =
      2*(∑ i ∈ range N, ∑ j ∈ range N, B i j) := by
    simp_rw [hsplit, sum_add_distrib]
    rw [sum_comm (f := fun i j => B j i)]
    ring
  have hstep (i k : ℕ) : B i (i+2*k+1) = 2*((1:ℝ)/(2*(k:ℝ)+1)^2) := by
    have hlt : i < i+2*k+1 := by omega
    simp only [B, ite_eq_left hlt, G, ite_eq_right hlt.ne]
    rw [show (i:ℝ) - ((i+2*k+1 : ℕ):ℝ) = -(2*(k:ℝ)+1) by push_cast; ring,
      neg_mul, Real.cos_neg, show (2*(k:ℝ)+1)*Real.pi = ((2*k+1:ℕ):ℝ)*Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi, (show Odd (2*k+1) from ⟨k, by omega⟩).neg_one_pow, neg_sq]
    ring
  have hrow (i : ℕ) (hi : i ∈ range (2*m)) :
      2*S ≤ ∑ j ∈ range N, B i j := by
    have hsub : (range K).image (fun k => i+2*k+1) ⊆ range N := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      simp only [mem_range] at hi hk ⊢
      dsimp [N]
      omega
    calc
      2*S = ∑ k ∈ range K, B i (i+2*k+1) := by dsimp [S]; rw [mul_sum]; exact sum_congr rfl (fun k _ => (hstep i k).symm)
      _ = ∑ j ∈ (range K).image (fun k => i+2*k+1), B i j := by
        symm
        apply sum_image
        intro a ha b hb hab
        change i+2*a+1 = i+2*b+1 at hab
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hB i j)
  have hsumB : (2*m:ℝ)* (2*S) ≤ ∑ i ∈ range N, ∑ j ∈ range N, B i j := by
    have hsub : range (2*m) ⊆ range N := by apply range_mono; dsimp [N]; omega
    calc
      _ = ∑ _i ∈ range (2*m), 2*S := by simp
      _ ≤ ∑ i ∈ range (2*m), ∑ j ∈ range N, B i j := sum_le_sum hrow
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sum_nonneg fun j _ => hB i j)
  have hmodal := integral_modal_sum f c Real.pi Real.pi_pos (by intro i j hij; exact Fin.ext (by change (i.val : ℝ) = j.val at hij; exact_mod_cast hij))
  have hcross (i j : Fin N) :
      (if i = j then 0 else (c i*c j - c i*c j*Real.cos ((f i-f j)*Real.pi))/(f i-f j)^2) =
        -G i j := by
    by_cases h : i=j
    · subst j; simp [G]
    · have hne : (i:ℕ) ≠ (j:ℕ) := fun hh => h (Fin.ext hh)
      simp only [G, ite_eq_right h, ite_eq_right hne, f,c,hcos]
      have hp : ((-1:ℝ)^i.val * (-1:ℝ)^j.val)^2 = 1 := by rw [mul_pow, hsq, hsq, one_mul]
      rw [show (-1:ℝ)^i.val * (-1:ℝ)^j.val - (-1:ℝ)^i.val * (-1:ℝ)^j.val *
        ((-1:ℝ)^i.val * (-1:ℝ)^j.val) = - (1 - (-1:ℝ)^i.val * (-1:ℝ)^j.val) by nlinarith only [hp]]
      ring
  simp_rw [hcross, sum_neg_distrib] at hmodal
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N, G i j)] at hmodal
  simp_rw [Fin.sum_univ_eq_sum_range] at hmodal
  have hD : (∑ i : Fin N, c i^2) = (N:ℝ) := by simp [c,hsq]
  have hGn : 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, G i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hGnonneg i j
  change C*(∑ i : Fin N, c i^2) < Real.pi^2 * |triangularMean Real.pi
    (fun t => ∑ i, ∑ j, c i*c j*Real.cos ((f i-f j)*t)) - ∑ i, c i^2|
  rw [hmodal, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/Real.pi^2), abs_neg, abs_of_nonneg hGn, hD]
  rw [show Real.pi^2 * (2/Real.pi^2 * (∑ i ∈ range N, ∑ j ∈ range N, G i j)) =
    2*(∑ i ∈ range N, ∑ j ∈ range N, G i j) by field_simp]
  rw [hsumG]
  have hN : (N:ℝ) = 2*((m:ℝ)+K) := by dsimp [N]; push_cast; ring
  rw [hN]
  nlinarith only [hlarge, hsumB]

#print axioms triangular_coefficient_sharp

#print axioms triangular_relative_error
end D5.S3.Quantum.Matrix.Jacobi.TriangularSpectralWindow
