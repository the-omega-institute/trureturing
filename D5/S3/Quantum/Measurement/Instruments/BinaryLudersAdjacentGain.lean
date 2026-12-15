/- GID: D5/S3/Quantum/Measurement/Instruments/BinaryLudersAdjacentGain
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/BinaryLudersAdjacentGain
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Adjacent inverse count columns attain the gain for a strictly ordered spectrum. -/

import D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Polynomial

/-! The sharp inverse gain is attained by adjacent count outcomes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain

open Finset Matrix Polynomial BinaryLudersCountRecovery BinaryLudersInverseCoefficients

variable {n : ℕ}

private def weight (nodes : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  |∏ i ∈ univ.erase j, (nodes i - nodes j)|⁻¹

private theorem weight_pos (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (j : Fin (n + 1)) : 0 < weight nodes j := by
  apply inv_pos.mpr
  rw [abs_pos]
  exact prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr fun e => (mem_erase.mp hi).1 (hmono.injective e)

private theorem gap_sign (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (j : Fin (n + 1)) :
    (∏ i ∈ univ.erase j, (nodes i - nodes j)) =
      (-1 : ℝ) ^ (j : ℕ) * |∏ i ∈ univ.erase j, (nodes i - nodes j)| := by
  classical
  have hfilter : (univ.erase j).filter (· < j) = Iio j := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  calc
    _ = ∏ i ∈ univ.erase j, (if i < j then (-1 : ℝ) else 1) * |nodes i - nodes j| := by
          apply prod_congr rfl
          intro i hi
          by_cases h : i < j
          · rw [ite_eq_left h, abs_of_neg (sub_neg.mpr (hmono h))]
            ring
          · rw [ite_eq_right h, one_mul,
              abs_of_nonneg (sub_nonneg.mpr (hmono.monotone (le_of_not_gt h)))]
    _ = _ := by
      rw [prod_mul_distrib, Finset.prod_ite, hfilter, prod_const, Fin.card_Iio, Finset.abs_prod]
      simp only [prod_const_one, mul_one]

private def aggregate (nodes : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ j, C (weight nodes j) * absolutePolynomial nodes j

private def nodePolynomial (nodes : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ j, C (weight nodes j) * ∏ i ∈ univ.erase j, (C (nodes i) - X)

private theorem nodePolynomial_eval (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (j : Fin (n + 1)) : (nodePolynomial nodes).eval (nodes j) = (-1 : ℝ) ^ (j : ℕ) := by
  classical
  simp only [nodePolynomial, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [sum_eq_single j]
  · rw [gap_sign nodes hmono j]
    have hpos := weight_pos nodes hmono j
    have hne : |∏ i ∈ univ.erase j, (nodes i - nodes j)| ≠ 0 := by
      intro h
      simp [weight, h] at hpos
    rw [weight]
    field_simp
  · intro i _ hij
    have hzero : (∏ k ∈ univ.erase i, (nodes k - nodes j)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩) (sub_self _)
    rw [hzero, mul_zero]
  · simp

private theorem exists_interlacing (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ η : Fin n → ℝ, StrictMono η ∧
      (∀ j, η j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ j, (nodePolynomial nodes).eval (η j) = 0 := by
  classical
  have h (j : Fin n) :
      ∃ x, x ∈ Set.Ioo (nodes j.castSucc) (nodes j.succ) ∧ (nodePolynomial nodes).eval x = 0 := by
    have hlt : nodes j.castSucc < nodes j.succ := hmono (by exact Nat.lt_succ_self _)
    let H := nodePolynomial nodes
    have hleft : H.eval (nodes j.castSucc) = (-1 : ℝ) ^ (j : ℕ) :=
      nodePolynomial_eval nodes hmono _
    have hright : H.eval (nodes j.succ) = -((-1 : ℝ) ^ (j : ℕ)) := by
      rw [nodePolynomial_eval nodes hmono, Fin.val_succ, pow_succ]
      ring
    have hx : (0 : ℝ) ∈ H.eval '' Set.Icc (nodes j.castSucc) (nodes j.succ) := by
      rcases le_total ((-1 : ℝ) ^ (j : ℕ)) 0 with hp | hp
      · apply intermediate_value_Icc hlt.le H.continuous.continuousOn
        rw [Set.mem_Icc, hleft, hright]
        exact ⟨hp, neg_nonneg.mpr hp⟩
      · apply intermediate_value_Icc' hlt.le H.continuous.continuousOn
        rw [Set.mem_Icc, hleft, hright]
        exact ⟨neg_nonpos.mpr hp, hp⟩
    obtain ⟨x, hx, hx0⟩ := hx
    change H.eval x = 0 at hx0
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hx0⟩
    · intro e
      rw [← e, hleft] at hx0
      exact (pow_ne_zero _ (by norm_num)) hx0
    · intro e
      rw [e, hright, neg_eq_zero] at hx0
      exact (pow_ne_zero _ (by norm_num)) hx0
  choose η hη hzero using h
  refine ⟨η, ?_, fun j => ⟨(hunit _).1.trans_lt (hη j).1, (hη j).2.trans_le (hunit _).2⟩, hzero⟩
  intro i j hij
  exact (hη i).2.trans ((hmono.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hη j).1)

private theorem affine_degree (a b : ℝ) : (C b * X + C a).natDegree ≤ 1 := by
  exact (natDegree_add_le_of_le (by simpa using natDegree_C_mul_X_pow_le b 1)
    (show (C a).natDegree ≤ 0 by simp)).trans (by decide)

private theorem affine_prod_degree {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, (C (1 - x i) * X + C (x i))).natDegree ≤ s.card :=
  (natDegree_prod_le _ _).trans <| by
    simpa using sum_le_sum (fun i (_ : i ∈ s) => affine_degree (x i) (1 - x i))

private theorem aggregate_factor (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ η : Fin n → ℝ, (∀ j, η j ∈ Set.Ioo (0 : ℝ) 1) ∧
      aggregate nodes = C (∑ j, weight nodes j) * ∏ i, (C (1 - η i) * X + C (η i)) := by
  classical
  obtain ⟨η, hmonoη, hη, hzero⟩ := exists_interlacing nodes hmono hunit
  refine ⟨η, hη, ?_⟩
  let ρ (x : ℝ) := -x / (1 - x)
  let P := C (∑ j, weight nodes j) * ∏ i, (C (1 - η i) * X + C (η i))
  have hsub (x y : ℝ) (hy : y < 1) :
      (1 - x) * ρ y + x = (x - y) * (1 - y)⁻¹ := by
    dsimp [ρ]
    have hne : 1 - y ≠ 0 := sub_ne_zero.mpr hy.ne'
    field_simp
    ring
  have hAρ (i : Fin n) : (aggregate nodes).eval (ρ (η i)) = 0 := by
    simp only [aggregate, absolutePolynomial, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_add, eval_X, hsub _ _ (hη i).2, prod_mul_distrib, prod_const,
      card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    have hz := hzero i
    simp only [nodePolynomial, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hz
    rw [hz, zero_mul]
  have hPρ (i : Fin n) : P.eval (ρ (η i)) = 0 := by
    simp only [P, eval_mul, eval_C, eval_prod, eval_add, eval_X, hsub _ _ (hη i).2]
    rw [prod_eq_zero (mem_univ i) (by rw [sub_self, zero_mul]), mul_zero]
  have h1 : (aggregate nodes).eval 1 = P.eval 1 := by
    simp only [aggregate, absolutePolynomial, P, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_add, eval_X, mul_one, sub_add_cancel, prod_const_one]
  have hdegA : (aggregate nodes).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_mul_le ..).trans
    simpa [absolutePolynomial] using affine_prod_degree (univ.erase i) nodes
  have hdegP : P.natDegree ≤ n := by
    apply (natDegree_mul_le ..).trans
    simpa only [P, natDegree_C, zero_add, card_univ, Fintype.card_fin] using
      affine_prod_degree univ η
  have hρneg (i : Fin n) : ρ (η i) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (hη i).1) (sub_pos.mpr (hη i).2)
  have hρinj : Function.Injective (ρ ∘ η) := by
    intro i j hij
    change -η i / (1 - η i) = -η j / (1 - η j) at hij
    apply hmonoη.injective
    have hcross := (div_eq_div_iff (sub_ne_zero.mpr (hη i).2.ne')
      (sub_ne_zero.mpr (hη j).2.ne')).mp hij
    linarith only [hcross]
  let Z := insert (1 : ℝ) (univ.image (ρ ∘ η))
  have hcard : Z.card = n + 1 := by
    have hn : (1 : ℝ) ∉ univ.image (ρ ∘ η) := by
      rintro hz
      obtain ⟨i, _, hi⟩ := mem_image.mp hz
      exact (not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1)) (hi ▸ hρneg i)
    simp [Z, card_insert_of_notMem hn, card_image_of_injective univ hρinj]
  by_contra hne
  have hZ : Z.val ⊆ (aggregate nodes - P).roots := by
    intro x hx
    apply (mem_roots (sub_ne_zero.mpr hne)).mpr
    change (aggregate nodes - P).eval x = 0
    rw [eval_sub, sub_eq_zero]
    have hmem : x ∈ Z := hx
    rcases mem_insert.mp hmem with rfl | hx
    · exact h1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (hAρ i).trans (hPρ i).symm
  have hle := (card_le_degree_of_subset_roots hZ).trans (natDegree_sub_le_of_le hdegA hdegP)
  omega

private def normalizedCoeff (P : Polynomial ℝ) (n k : ℕ) : ℝ :=
  P.coeff k / (n.choose k : ℝ)

private theorem normalizedCoeff_above (P : Polynomial ℝ) {n k : ℕ} (h : n < k) :
    normalizedCoeff P n k = 0 := by
  simp [normalizedCoeff, Nat.choose_eq_zero_of_lt h]

private theorem coeff_affine_mul (P : Polynomial ℝ) (a b : ℝ) (k : ℕ) :
    ((C b * X + C a) * P).coeff (k + 1) = a * P.coeff (k + 1) + b * P.coeff k := by
  rw [add_mul, coeff_add, mul_assoc, mul_comm X P, coeff_C_mul, coeff_mul_X, coeff_C_mul]
  ring

private theorem normalizedCoeff_mul_zero (P : Polynomial ℝ) (a b : ℝ) (n : ℕ) :
    normalizedCoeff ((C b * X + C a) * P) (n + 1) 0 = a * normalizedCoeff P n 0 := by
  simp [normalizedCoeff, add_mul, mul_assoc, coeff_mul]

private theorem normalizedCoeff_mul_succ (P : Polynomial ℝ) (a b : ℝ) {n k : ℕ}
    (hdeg : P.natDegree ≤ n) (hk : k ≤ n) :
    (n + 1 : ℝ) * normalizedCoeff ((C b * X + C a) * P) (n + 1) (k + 1) =
      ((n : ℝ) - k) * a * normalizedCoeff P n (k + 1) +
        (k + 1 : ℝ) * b * normalizedCoeff P n k := by
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hchoose' : (0 : ℝ) < (n + 1).choose (k + 1) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hk)
  have hright : (n + 1 : ℝ) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold normalizedCoeff
  rw [coeff_affine_mul]
  have hr : (n + 1 : ℝ) * (b * P.coeff k / ((n + 1).choose (k + 1) : ℝ)) =
      (k + 1 : ℝ) * b * (P.coeff k / (n.choose k : ℝ)) := by
    field_simp
    linear_combination b * P.coeff k * hright
  rw [add_div, mul_add, hr]
  congr 1
  by_cases hkn : k < n
  · have hc : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkn
    have hl : (n.choose (k + 1) : ℝ) * (n + 1) =
        ((n + 1).choose (k + 1) : ℝ) * ((n : ℝ) - k) := by
      have h := Nat.choose_mul_succ_eq n (k + 1)
      rw [Nat.succ_sub_succ_eq_sub] at h
      exact_mod_cast h
    field_simp
    linear_combination a * P.coeff (k + 1) * hl
  · have hkn' : k = n := le_antisymm hk (le_of_not_gt hkn)
    subst k
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_succ_self _))]
    simp

private theorem four_term_identity (a b A B p q r s : ℝ) :
    (A * a * q + B * b * p)^2 -
        ((A + 1) * a * p + (B - 1) * b * r) *
        ((A - 1) * a * s + (B + 1) * b * q) =
      (a*q - b*p)^2 + a^2 * (A^2 - 1) * (q^2 - p*s) +
        b^2 * (B^2 - 1) * (p^2 - r*q) +
        a*b*(A-1)*(B-1)*(p*q-r*s) := by ring

private theorem normalizedCoeff_step (P : Polynomial ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hdeg : P.natDegree ≤ n)
    (hpos : ∀ k ≤ n, 0 < normalizedCoeff P n k)
    (hlc : ∀ k, k + 1 ≤ n → normalizedCoeff P n k * normalizedCoeff P n (k + 2) ≤
      (normalizedCoeff P n (k + 1))^2) :
    let Q := C b * X + C a
    (Q * P).natDegree ≤ n + 1 ∧
    (∀ k ≤ n + 1, 0 < normalizedCoeff (Q * P) (n + 1) k) ∧
    (∀ k, k + 1 ≤ n → normalizedCoeff (Q * P) (n + 1) k *
      normalizedCoeff (Q * P) (n + 1) (k + 2) ≤ (normalizedCoeff (Q * P) (n + 1) (k + 1))^2) := by
  dsimp only
  let p := normalizedCoeff P n
  let q := normalizedCoeff ((C b * X + C a) * P) (n + 1)
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hp (k : ℕ) : 0 ≤ p k := by
    by_cases hk : k ≤ n
    · exact (hpos k hk).le
    · exact (normalizedCoeff_above P (lt_of_not_ge hk)).ge
  have hzero : q 0 = a * p 0 := normalizedCoeff_mul_zero P a b n
  have hq (k : ℕ) (hk : k ≤ n) :
      (n + 1 : ℝ) * q (k + 1) =
        ((n : ℝ) - k) * a * p (k + 1) + (k + 1 : ℝ) * b * p k :=
    normalizedCoeff_mul_succ P a b hdeg hk
  refine ⟨?_, ?_, ?_⟩
  · have hh := natDegree_mul_le_of_le (affine_degree a b) hdeg
    simpa only [Nat.add_comm] using hh
  · change ∀ k ≤ n + 1, 0 < q k
    intro k hk
    cases k with
    | zero => rw [hzero]; exact mul_pos ha (hpos 0 (Nat.zero_le n))
    | succ k =>
      have hk' : k ≤ n := by omega
      apply pos_of_mul_pos_right _ hn.le
      rw [hq k hk']
      have hnk : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk')
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hnk ha.le) (hp _))
        (mul_pos (mul_pos (by positivity) hb) (hpos _ hk'))
  · change ∀ k, k + 1 ≤ n → q k * q (k + 2) ≤ (q (k + 1)) ^ 2
    intro k hk
    let A := (n : ℝ) - k
    let B := (k : ℝ) + 1
    let r := if k = 0 then 0 else p (k - 1)
    have hA : 1 ≤ A := by
      have hh : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      dsimp [A]
      linarith
    have hB : 1 ≤ B := by
      have hk0 : 0 ≤ (k : ℝ) := by positivity
      dsimp [B]
      linarith
    have hleft : (n + 1 : ℝ) * q k = (A + 1) * a * p k + (B - 1) * b * r := by
      cases k with
      | zero => simp [hzero, A, B, r]; ring
      | succ i =>
        rw [hq i (by omega)]
        simp only [A, B, r, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_succ]
        ring
    have hmid : (n + 1 : ℝ) * q (k + 1) = A * a * p (k + 1) + B * b * p k :=
      hq k (by omega)
    have hright : (n + 1 : ℝ) * q (k + 2) =
        (A - 1) * a * p (k + 2) + (B + 1) * b * p (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, hq (k + 1) hk]
      push_cast [A, B]
      ring
    have hprev : r * p (k + 1) ≤ (p k)^2 := by
      cases k with
      | zero => simpa [r] using sq_nonneg (p 0)
      | succ i => simpa [r] using hlc i (by omega)
    have hnext : p k * p (k + 2) ≤ (p (k + 1))^2 := hlc k hk
    have hmixed : r * p (k + 2) ≤ p k * p (k + 1) := by
      have hmul := mul_le_mul hprev hnext (mul_nonneg (hp _) (hp _)) (sq_nonneg _)
      apply le_of_mul_le_mul_left _ (mul_pos (hpos k (by omega)) (hpos (k + 1) hk))
      convert hmul using 1 <;> ring
    have hAsq : 0 ≤ A^2 - 1 := by nlinarith only [hA, sq_nonneg (A - 1)]
    have hBsq : 0 ≤ B^2 - 1 := by nlinarith only [hB, sq_nonneg (B - 1)]
    have hdiff : 0 ≤ ((n + 1 : ℝ) * q (k + 1))^2 -
        ((n + 1 : ℝ) * q k) * ((n + 1 : ℝ) * q (k + 2)) := by
      rw [hleft, hmid, hright, four_term_identity]
      exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hAsq) (sub_nonneg.mpr hnext)))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hBsq) (sub_nonneg.mpr hprev)))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hA))
          (sub_nonneg.mpr hB)) (sub_nonneg.mpr hmixed))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    nlinarith only [hdiff]

private theorem normalizedCoeff_product {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    let P := ∏ i ∈ s, (C (b i) * X + C (a i))
    P.natDegree ≤ s.card ∧
    (∀ k ≤ s.card, 0 < normalizedCoeff P s.card k) ∧
    (∀ k, k + 1 < s.card → normalizedCoeff P s.card k * normalizedCoeff P s.card (k + 2) ≤
      (normalizedCoeff P s.card (k + 1))^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, Nat.le_zero]
    refine ⟨by simp, ?_, fun k hk => by omega⟩
    intro k hk
    subst k
    norm_num [normalizedCoeff]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    obtain ⟨hdeg, hpos, hlc⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj))
    let P := ∏ j ∈ s, (C (b j) * X + C (a j))
    have hboundary k (hk : k + 1 ≤ s.card) :
        normalizedCoeff P s.card k * normalizedCoeff P s.card (k + 2) ≤
          (normalizedCoeff P s.card (k + 1))^2 := by
      by_cases h : k + 1 < s.card
      · exact hlc k h
      · have hz := normalizedCoeff_above (∏ j ∈ s, (C (b j) * X + C (a j)))
          (by omega : s.card < k + 2)
        change normalizedCoeff P s.card (k + 2) = 0 at hz
        rw [hz, mul_zero]
        exact sq_nonneg _
    simpa only [Nat.lt_succ_iff] using normalizedCoeff_step _
      (ha i (mem_insert_self _ _)) (hb i (mem_insert_self _ _)) hdeg hpos hboundary

private theorem signed_comp (nodes : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (signedPolynomial nodes j).comp (C (-1) * X) =
      C ((-1 : ℝ)^n) * absolutePolynomial nodes j := by
  rw [signedPolynomial, absolutePolynomial, ← coe_compRingHom_apply, _root_.map_prod]
  have h (i : Fin (n + 1)) :
      compRingHom (C (-1) * X) (C (1 - nodes i) * X - C (nodes i)) =
        C (-1) * (C (1 - nodes i) * X + C (nodes i)) := by
    simp [coe_compRingHom_apply]
    ring
  simp_rw [h, prod_mul_distrib, prod_const, ← map_pow]
  simp

private theorem sign_square (k : ℕ) : ((-1 : ℝ)^k) * ((-1 : ℝ)^k) = 1 := by
  rw [← mul_pow]
  norm_num

private theorem checkerboard (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) (j k : Fin (n + 1)) :
    (countMatrix n nodes)⁻¹ j k = (-1 : ℝ)^((j : ℕ) + (k : ℕ)) *
      |(countMatrix n nodes)⁻¹ j k| := by
  let g := ∏ i ∈ univ.erase j, (nodes i - nodes j)
  let d := ∏ i ∈ univ.erase j, (nodes j - nodes i)
  have hd : d = (-1 : ℝ)^n * g := by
    have h (i : Fin (n + 1)) : nodes j - nodes i = -(nodes i - nodes j) := by ring
    have hgprod : d = ∏ i ∈ univ.erase j, -(nodes i - nodes j) :=
      prod_congr rfl (fun i _ => h i)
    rw [hgprod, prod_neg]
    simp [g]
  have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff k) (signed_comp nodes j)
  change ((signedPolynomial nodes j).comp (C (-1) * X)).coeff k =
    (C ((-1 : ℝ)^n) * absolutePolynomial nodes j).coeff k at hcoeff
  rw [comp_C_mul_X_coeff, coeff_C_mul] at hcoeff
  have ha : |d| = |g| := by rw [hd, abs_mul]; simp [abs_pow]
  have hg : g = (-1 : ℝ)^(j : ℕ) * |g| := gap_sign nodes hmono j
  have hchoose : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (k : ℕ) ≤ n)).ne'
  have hgap : |g| ≠ 0 := by
    have hw := weight_pos nodes hmono j
    change 0 < |g|⁻¹ at hw
    exact (inv_pos.mp hw).ne'
  have hsign (i : ℕ) : (-1 : ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨he, habs⟩ := inverse_entries nodes hmono j k
  have hnorm := habs hunit
  change _ = (signedPolynomial nodes j).coeff k / ((n.choose k : ℝ)*d) at he
  change _ = (absolutePolynomial nodes j).coeff k / ((n.choose k : ℝ)*|d|) at hnorm
  have hnum : (signedPolynomial nodes j).coeff k =
      ((-1 : ℝ)^n * (-1 : ℝ)^(k : ℕ)) * (absolutePolynomial nodes j).coeff k := by
    calc
      _ = ((signedPolynomial nodes j).coeff k * (-1 : ℝ)^(k : ℕ)) * (-1 : ℝ)^(k : ℕ) := by
        rw [mul_assoc, sign_square, mul_one]
      _ = _ := by rw [hcoeff]; ring
  have hd' : d = (-1 : ℝ)^n * ((-1 : ℝ)^(j : ℕ) * |g|) :=
    hd.trans (congrArg (fun x => (-1 : ℝ)^n * x) hg)
  have hsigns : (-1 : ℝ)^(j : ℕ) * (-1 : ℝ)^(k : ℕ) * ((-1 : ℝ)^n * (-1 : ℝ)^(j : ℕ)) =
      (-1 : ℝ)^n * (-1 : ℝ)^(k : ℕ) := by
    calc
      _ = ((-1 : ℝ)^(j : ℕ) * (-1 : ℝ)^(j : ℕ)) * ((-1 : ℝ)^n * (-1 : ℝ)^(k : ℕ)) := by
        ring
      _ = _ := by rw [sign_square, one_mul]
  rw [hnorm, he, hnum, ha, hd', pow_add, ← hsigns]
  field_simp [hchoose, hgap, hsign]

private def columnNorm (nodes : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j, |(countMatrix n nodes)⁻¹ j k|

private theorem columnNorm_profile (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) (k : Fin (n + 1)) :
    columnNorm nodes k = normalizedCoeff (aggregate nodes) n k := by
  simp only [columnNorm, aggregate, normalizedCoeff, finsetSum_coeff, coeff_C_mul, sum_div]
  apply sum_congr rfl
  intro j _
  rw [(inverse_entries nodes hmono j k).2 hunit]
  have h (i : Fin (n + 1)) : nodes j - nodes i = -(nodes i - nodes j) := by ring
  have hd : (∏ i ∈ univ.erase j, (nodes j - nodes i)) =
      ∏ i ∈ univ.erase j, -(nodes i - nodes j) :=
    prod_congr rfl (fun i _ => h i)
  simp only [weight, hd, prod_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem adjacent_distance (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) :
    inverseColumnDistance nodes k.castSucc k.succ =
      (1 / 2 : ℝ) * (columnNorm nodes k.castSucc + columnNorm nodes k.succ) := by
  unfold inverseColumnDistance D5.S3.TotalVariation.Pinsker.totalVariation columnNorm
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  let u := (countMatrix n nodes)⁻¹ j k.castSucc
  let v := (countMatrix n nodes)⁻¹ j k.succ
  let s := (-1 : ℝ)^((j : ℕ) + (k : ℕ))
  have hu : u = s * |u| := checkerboard nodes hmono hunit j k.castSucc
  have hv : v = -(s * |v|) := by
    calc
      v = (-1 : ℝ)^((j : ℕ) + (k.succ : ℕ)) * |v| :=
        checkerboard nodes hmono hunit j k.succ
      _ = _ := by
        rw [Fin.val_succ, ← Nat.add_assoc, pow_succ]
        dsimp [s]
        ring
  change |u - v| = |u| + |v|
  conv_lhs => rw [hu, hv]
  rw [sub_neg_eq_add, ← mul_add, abs_mul,
    abs_of_nonneg (show 0 ≤ |u| + |v| from add_nonneg (abs_nonneg _) (abs_nonneg _))]
  simp [s, abs_pow]

private theorem profile_between {S : ℕ → ℝ} (hpos : ∀ k ≤ n, 0 < S k)
    (hzero : ∀ k > n, S k = 0)
    (hlc : ∀ k, k + 1 < n → S k * S (k + 2) ≤ (S (k + 1))^2)
    {k m l : ℕ} (hkm : k ≤ m) (hml : m ≤ l) (hln : l ≤ n) :
    min (S k) (S l) ≤ S m := by
  let R (k : ℕ) := S (k + 1) / S k
  have hR : Antitone R := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i + 1 < n
    · apply (div_le_div_iff₀ (hpos (i + 1) (by omega)) (hpos i (by omega))).mpr
      rw [← pow_two, mul_comm]
      exact hlc i hi
    · have hR0 : R (i + 1) = 0 := by simp [R, hzero _ (by omega : n < i + 1 + 1)]
      rw [hR0]
      have hS (j : ℕ) : 0 ≤ S j := by
        by_cases hj : j ≤ n
        · exact (hpos j hj).le
        · rw [hzero _ (by omega)]
      exact div_nonneg (hS _) (hS _)
  by_cases hm : R m ≤ 1
  · have hstep (i : ℕ) (hmi : m ≤ i) : S (i + 1) ≤ S i := by
      have hr := (hR hmi).trans hm
      by_cases hi : i ≤ n
      · have hh := (div_le_iff₀ (hpos i hi)).mp hr
        simpa using hh
      · rw [hzero i (by omega), hzero (i + 1) (by omega)]
    exact (min_le_right _ _).trans (antitoneOn_nat_Ici_of_succ_le hstep
      (Set.mem_Ici.mpr (le_refl m)) (Set.mem_Ici.mpr hml) hml)
  · have hstep (i : ℕ) : S (min i m) ≤ S (min (i + 1) m) := by
      by_cases hi : i < m
      · rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ m)]
        have hr := (le_of_not_ge hm).trans (hR hi.le)
        have hh := (le_div_iff₀ (hpos i (by omega))).mp hr
        simpa using hh
      · rw [min_eq_right (by omega : m ≤ i), min_eq_right (by omega : m ≤ i + 1)]
    have hh := monotone_nat_of_le_succ hstep hkm
    rw [min_eq_left hkm, min_self] at hh
    exact (min_le_left _ _).trans hh

private theorem aggregate_profile (nodes : Fin (n + 1) → ℝ) (hmono : StrictMono nodes)
    (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) :
    let S := normalizedCoeff (aggregate nodes) n
    (∀ k ≤ n, 0 < S k) ∧ (∀ k > n, S k = 0) ∧
      (∀ k, k + 1 < n → S k * S (k + 2) ≤ (S (k + 1))^2) := by
  dsimp only
  obtain ⟨η, hη, hfac⟩ := aggregate_factor nodes hmono hunit
  obtain ⟨_, hpos, hlc⟩ := normalizedCoeff_product (univ : Finset (Fin n)) η
    (fun i => 1 - η i) (fun i _ => (hη i).1) (fun i _ => sub_pos.mpr (hη i).2)
  simp only [card_univ, Fintype.card_fin] at hpos hlc
  have hw : 0 < ∑ j, weight nodes j :=
    sum_pos (fun j _ => weight_pos nodes hmono j) univ_nonempty
  have hnorm (P : Polynomial ℝ) (c : ℝ) (k : ℕ) :
      normalizedCoeff (C c * P) n k = c * normalizedCoeff P n k := by
    rw [normalizedCoeff, coeff_C_mul, mul_div_assoc, ← normalizedCoeff]
  refine ⟨?_, fun k hk => normalizedCoeff_above _ hk, ?_⟩
  · intro k hk
    rw [hfac, hnorm]
    exact mul_pos hw (hpos k hk)
  · intro k hk
    simp only [hfac, hnorm]
    have h := mul_le_mul_of_nonneg_left (hlc k hk) (sq_nonneg (∑ j, weight nodes j))
    convert h using 1 <;> ring

/-- For a strictly ordered spectrum in the closed unit interval, the maximum inverse
column distance equals half the largest sum of adjacent column norms. -/
theorem inverse_gain_eq_adjacent_max {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (hn : 0 < n) (hmono : StrictMono nodes) (hunit : ∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) :
    inverseGain nodes =
      (1 / 2 : ℝ) * univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun k : Fin n =>
        (∑ j, |(countMatrix n nodes)⁻¹ j k.castSucc|) +
          ∑ j, |(countMatrix n nodes)⁻¹ j k.succ|) := by
  let S := normalizedCoeff (aggregate nodes) n
  obtain ⟨hpos, hzero, hlc⟩ := aggregate_profile nodes hmono hunit
  have hS (k : Fin (n + 1)) : columnNorm nodes k = S k := columnNorm_profile nodes hmono hunit k
  let N (k : Fin n) := columnNorm nodes k.castSucc + columnNorm nodes k.succ
  let M := univ.sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) N
  have hle (k : Fin n) : N k ≤ M := le_sup' N (mem_univ k)
  change inverseGain nodes = (1 / 2 : ℝ) * M
  apply le_antisymm
  · unfold inverseGain
    apply sup'_le
    intro ab _
    rcases ab with ⟨i, j⟩
    have hsymm : inverseColumnDistance nodes i j = inverseColumnDistance nodes j i := by
      simp only [inverseColumnDistance, D5.S3.TotalVariation.Pinsker.totalVariation, abs_sub_comm]
    have hbound (k l : Fin (n + 1)) (hkl : k < l) :
        inverseColumnDistance nodes k l ≤ (1 / 2 : ℝ) * M := by
      have htriangle : inverseColumnDistance nodes k l ≤
          (1 / 2 : ℝ) * (columnNorm nodes k + columnNorm nodes l) := by
        unfold inverseColumnDistance D5.S3.TotalVariation.Pinsker.totalVariation columnNorm
        rw [← sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro r _
        have ht := abs_add_le ((countMatrix n nodes)⁻¹ r k) (-((countMatrix n nodes)⁻¹ r l))
        simpa only [sub_eq_add_neg, abs_neg] using ht
      apply htriangle.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases h : S l ≤ S k
      · let t : Fin n := ⟨k, by omega⟩
        have hmin := profile_between hpos hzero hlc
          (show (k : ℕ) ≤ (k : ℕ) + 1 by omega)
          (show (k : ℕ) + 1 ≤ (l : ℕ) from hkl) (show (l : ℕ) ≤ n by omega)
        rw [min_eq_right h] at hmin
        have ht : t.castSucc = k := Fin.ext rfl
        have hcol : columnNorm nodes l ≤ columnNorm nodes t.succ := by
          rw [hS, hS]
          exact hmin
        exact (add_le_add_right hcol (columnNorm nodes k)).trans (by
          simpa only [N, ht] using hle t)
      · let t : Fin n := ⟨(l : ℕ) - 1, by omega⟩
        have ht : t.succ = l := Fin.ext (by dsimp [t]; omega)
        have hmin := profile_between hpos hzero hlc
          (show (k : ℕ) ≤ (l : ℕ) - 1 by omega)
          (show (l : ℕ) - 1 ≤ (l : ℕ) by omega) (show (l : ℕ) ≤ n by omega)
        rw [min_eq_left (le_of_not_ge h)] at hmin
        have hcol : columnNorm nodes k ≤ columnNorm nodes t.castSucc := by
          rw [hS, hS]
          exact hmin
        exact (add_le_add_left hcol (columnNorm nodes l)).trans (by
          simpa only [N, ht] using hle t)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hbound i j hij
    · have hM : 0 ≤ M :=
        (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)).trans
          (hle ⟨0, hn⟩)
      simpa [inverseColumnDistance, D5.S3.TotalVariation.Pinsker.totalVariation] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hM
    · rw [hsymm]
      exact hbound j i hji
  · obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ :
      (univ : Finset (Fin n)).Nonempty) N
    change M = N k at hk
    rw [hk]
    change (1 / 2 : ℝ) * (columnNorm nodes k.castSucc + columnNorm nodes k.succ) ≤ _
    rw [← adjacent_distance nodes hmono hunit k]
    exact le_sup' (s := univ) (b := (k.castSucc, k.succ))
      (fun ab : Fin (n + 1) × Fin (n + 1) => inverseColumnDistance nodes ab.1 ab.2) (mem_univ _)

#print axioms inverse_gain_eq_adjacent_max
end D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain
