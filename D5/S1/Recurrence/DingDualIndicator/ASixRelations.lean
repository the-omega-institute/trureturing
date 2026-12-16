/- GID: D5/S1/Recurrence/DingDualIndicator/ASixRelations
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/ASixRelations
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Three adjacent selectors generate the polynomial relations of Ding’s modulus-six digit series. -/

import D5.S1.Recurrence.DingDualIndicator.ASixDigitModel

/-! The polynomial relations of the 24-coordinate series, before and after dilation. -/

open scoped BigOperators Matrix
open Matrix

set_option backward.isDefEq.respectTransparency false

namespace D5.S1.Recurrence.DingDualIndicator.ASix

open D5.S1.Recurrence.DingDualIndicator

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

/-- The two digit matrices combined as a polynomial transition. -/
def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 24) (Fin 24) R :=
  (evenDigit.map (Nat.castRingHom R)) + x • (oddDigit.map (Nat.castRingHom R))

/-- The selector pencil, with the predecessor weighted by the series variable. -/
def selectors {R : Type*} [CommRing R] (x : R) : Matrix (Fin 3) (Fin 24) R :=
  leftSelector.map (Nat.castRingHom R) - x • rightSelector.map (Nat.castRingHom R)

/-- The coordinate series of the source digit vector. -/
noncomputable def W (i : Fin 24) : Series :=
  PowerSeries.mk fun n => (digitVector n i : ℚ)

/-- The ordinary generating series of Ding’s modulus-six recurrence. -/
noncomputable def aSixSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aSix n : ℚ)

private theorem transition_apply {R : Type*} [CommRing R] (x : R) (i j : Fin 24) :
    transition x i j = (evenDigit i j : R) + x * (oddDigit i j : R) := rfl

private theorem selectors_apply {R : Type*} [CommRing R] (x : R) (i : Fin 3) (j : Fin 24) :
    selectors x i j = (leftSelector i j : R) - x * (rightSelector i j : R) := rfl

theorem map_transition {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (transition x).map f = transition (f x) := by
  ext i j
  simp [transition_apply]

theorem map_selectors {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (selectors x).map f = selectors (f x) := by
  ext i j
  simp [selectors_apply]

private theorem coeff_transition (i j : Fin 24) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * f) =
      (evenDigit i j : ℚ) * PowerSeries.coeff n f +
        (oddDigit i j : ℚ) * PowerSeries.coeff n (PowerSeries.X * f) := by
  rw [transition_apply]
  change PowerSeries.coeff n (((evenDigit i j : Series) +
    PowerSeries.X * (oddDigit i j : Series)) * f) = _
  rw [add_mul, mul_assoc, mul_left_comm PowerSeries.X]
  simp

set_option maxHeartbeats 600000 in
-- Keep the finite sums folded during symbolic rewriting.
theorem W_recurrence :
    W = transition (PowerSeries.X : Series) *ᵥ (twice ∘ W) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, coeff_transition, Function.comp_apply]
  rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with he | ho
  · generalize n / 2 = m at he
    subst n
    have hvanish (j : Fin 24) : PowerSeries.coeff (2*m) (PowerSeries.X * twice (W j)) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by omega, PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, add_zero]
    simp only [expand, twice, PowerSeries.coeff_expand_mul, W, PowerSeries.coeff_mk]
    simpa only [mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_even m) i)
  · generalize n / 2 = m at ho
    subst n
    have hvanish (j : Fin 24) : PowerSeries.coeff (2*m+1) (twice (W j)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul]
    simp only [expand, twice, PowerSeries.coeff_expand_mul, W, PowerSeries.coeff_mk]
    simpa only [mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_odd m) i)

theorem series_output : aSixSeries = (fun i => (fullOutput i : Series)) ⬝ᵥ W := by
  ext n
  have hc (i : Fin 24) : PowerSeries.coeff n ((fullOutput i : Series) * W i) =
      (fullOutput i : ℚ) * (digitVector n i : ℚ) := by
    rw [← map_natCast (PowerSeries.C : ℚ →+* Series) (fullOutput i),
      PowerSeries.coeff_C_mul, W, PowerSeries.coeff_mk]
  simp only [aSixSeries, PowerSeries.coeff_mk, dotProduct, map_sum, hc]
  exact_mod_cast digitVector_read n

private theorem transport {R : Type*} [CommRing R] (x : R) :
    selectors x * transition x = (selectors (x^2)).submatrix exchange id := by
  have h₀ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
    selector_digits.1
  have h₁ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
    selector_digits.2.1
  have h₂ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
    selector_digits.2.2
  simp only [Matrix.map_mul] at h₀ h₁ h₂
  unfold selectors transition
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, h₀, h₁, h₂, smul_smul, ← pow_two]
  have h : ∀ a b c : Matrix (Fin 3) (Fin 24) R, a + b - (b + c) = a - c := by
    intros
    abel
  rw [h]
  rfl

private theorem selector_coeff (i : Fin 3) (n : ℕ) :
    PowerSeries.coeff n ((selectors (PowerSeries.X : Series) *ᵥ W) i) =
      ((leftSelector *ᵥ digitVector n) i : ℚ) -
        if n = 0 then 0 else ((rightSelector *ᵥ digitVector (n-1)) i : ℚ) := by
  have hc (m j : ℕ) (f : Series) :
      PowerSeries.coeff n (((m : Series) - PowerSeries.X * (j : Series)) * f) =
      (m : ℚ) * PowerSeries.coeff n f - (j : ℚ) * PowerSeries.coeff n (PowerSeries.X * f) := by
    rw [sub_mul, mul_assoc, mul_left_comm PowerSeries.X]
    simp
  cases n with
  | zero =>
    simp only [mulVec, dotProduct, selectors_apply, map_sum, hc, W, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, ite_true, Nat.cast_sum, Nat.cast_mul]
  | succ n =>
    simp only [mulVec, dotProduct, selectors_apply, map_sum, hc, Finset.sum_sub_distrib, W,
      PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, Nat.succ_sub_one, Nat.succ_ne_zero,
      ite_false, Nat.cast_sum, Nat.cast_mul]

set_option maxHeartbeats 600000 in
-- Keep the finite sums folded during symbolic rewriting.
theorem selector_series : selectors (PowerSeries.X : Series) *ᵥ W = 0 := by
  funext i
  ext n
  rw [selector_coeff, Pi.zero_apply, map_zero]
  apply sub_eq_zero.mpr
  have h := congrArg (Nat.cast : ℕ → ℚ) (congrFun (selector_adjacent n) i)
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    rw [ite_eq_left hn] at h
    exact h
  · rw [ite_eq_right hn]
    rwa [ite_eq_right hn] at h

private theorem expand_emb {d : ℕ} (hd : d ≠ 0) (p : Poly) :
    expand d hd (emb p) = emb (Polynomial.expand ℚ d p) := by
  ext n
  change _ = PowerSeries.coeff n ((Polynomial.expand ℚ d p : Poly) : Series)
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hd)]
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp [expand, emb, PowerSeries.coeff_expand_mul, hd]
  · rw [PowerSeries.coeff_expand_of_not_dvd d hd _ h, ite_eq_right h]

theorem selector_dilate (d : ℕ) (hd : d ≠ 0) :
    selectors ((PowerSeries.X : Series)^d) *ᵥ (expand d hd ∘ W) = 0 := by
  funext i
  have h := congrArg (fun v : Fin 3 → Series => (expand d hd).toRingHom (v i)) selector_series
  change (expand d hd).toRingHom ((selectors PowerSeries.X *ᵥ W) i) =
    (expand d hd).toRingHom 0 at h
  rw [RingHom.map_mulVec, map_selectors, map_zero] at h
  have hx : (expand d hd).toRingHom PowerSeries.X = PowerSeries.X ^ d :=
    PowerSeries.expand_X d hd
  rwa [hx] at h

private theorem selector_relation (f : Fin 3 → Poly) :
    (emb ∘ (f ᵥ* selectors (Polynomial.X : Poly))) ⬝ᵥ W = 0 := by
  rw [show emb ∘ (f ᵥ* selectors (Polynomial.X : Poly)) =
      (emb ∘ f) ᵥ* selectors (PowerSeries.X : Series) by
    funext i
    change emb ((f ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_selectors]
    simp [emb], ← dotProduct_mulVec, selector_series, dotProduct_zero]

private theorem polynomial_decompose {d : ℕ} (hd : d ≠ 0) (p : Poly) :
    p = ∑ r : Fin d, Polynomial.X ^ r.val * Polynomial.expand ℚ d (sectionPoly r p) := by
  apply Polynomial.coe_injective ℚ
  change emb p = emb _
  rw [section_decomposition hd]
  simp only [map_sum, map_mul, map_pow, ← expand_emb hd]
  rw [show emb Polynomial.X = PowerSeries.X from Polynomial.coe_X]

/-- Reconstruct the polynomial after recombining its residue sections. -/
private theorem sections_recombine {d : ℕ} (hd : d ≠ 0)
    (p : Fin 24 → Poly) (f : Fin d → Fin 3 → Poly)
    (h : ∀ r, sectionPoly r ∘ p = f r ᵥ* selectors (Polynomial.X : Poly)) :
    ∃ g : Fin 3 → Poly, p = g ᵥ* selectors (Polynomial.X ^ d) := by
  let g : Fin 3 → Poly := fun i =>
    ∑ r : Fin d, Polynomial.X ^ r.val * Polynomial.expand ℚ d (f r i)
  refine ⟨g, ?_⟩
  funext i
  conv_lhs => rw [polynomial_decompose hd (p i)]
  simp only [vecMul, dotProduct, g, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hr := congrFun (h r) i
  change sectionPoly r (p i) = (f r ᵥ* selectors (Polynomial.X : Poly)) i at hr
  rw [hr]
  change Polynomial.X ^ r.val * (Polynomial.expand ℚ d).toRingHom
    ((f r ᵥ* selectors (Polynomial.X : Poly)) i) = _
  rw [RingHom.map_vecMul, map_selectors]
  have hx : (Polynomial.expand ℚ d).toRingHom Polynomial.X = Polynomial.X ^ d :=
    Polynomial.expand_X d
  rw [hx]
  simp only [Function.comp_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private theorem after_transition (p : Fin 24 → Poly) (h : (emb ∘ p) ⬝ᵥ W = 0) :
    (emb ∘ (p ᵥ* transition (Polynomial.X : Poly))) ⬝ᵥ (twice ∘ W) = 0 := by
  have hp : emb ∘ (p ᵥ* transition (Polynomial.X : Poly)) =
      (emb ∘ p) ᵥ* transition (PowerSeries.X : Series) := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_transition]
    simp [emb]
  rw [hp, ← dotProduct_mulVec, ← W_recurrence]
  exact h

private theorem transition_degree (i j : Fin 24) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 := by
  rw [transition_apply]
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le_of_le
      (show Polynomial.X.natDegree ≤ 1 by simp)
      (show (oddDigit i j : Poly).natDegree ≤ 0 by simp)

private theorem section_after_transition_degree (p : Fin 24 → Poly) (D : ℕ)
    (hp : ∀ i, (p i).natDegree ≤ D) (r : Fin 2) (i : Fin 24) :
    (sectionPoly r ((p ᵥ* transition (Polynomial.X : Poly)) i)).natDegree ≤ (D+1)/2 := by
  have h : ((p ᵥ* transition (Polynomial.X : Poly)) i).natDegree ≤ D+1 := by
    change (∑ j, p j * transition (Polynomial.X : Poly) j i).natDegree ≤ D+1
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le_of_le (hp j) (transition_degree j i)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sectionPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

private theorem undo_transport (g : Fin 3 → Poly) :
    ((g ∘ exchange) ᵥ* selectors (Polynomial.X : Poly)) ᵥ* transition Polynomial.X =
      g ᵥ* selectors (Polynomial.X^2 : Poly) := by
  rw [vecMul_vecMul, transport]
  funext i
  simp only [vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply, id_eq]
  exact Fintype.sum_equiv exchange _ _ (fun _ => rfl)

/-- A nonzero transition determinant and completeness in degree one imply
completeness under arbitrary positive dilation by Cartier descent. -/
private theorem relations_of_degree_one
    (hdet : (transition (Polynomial.X : Poly)).det ≠ 0)
    (hbase : ∀ p : Fin 24 → Poly, (∀ i, (p i).natDegree ≤ 1) →
      (emb ∘ p) ⬝ᵥ W = 0 → ∃ f : Fin 3 → Poly, p = f ᵥ* selectors Polynomial.X)
    (d : ℕ) (hd : d ≠ 0) (p : Fin 24 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (expand d hd ∘ W) = 0) :
    ∃ f : Fin 3 → Poly, p = f ᵥ* selectors (Polynomial.X^d) := by
  have hall (D : ℕ) (q : Fin 24 → Poly) (hq : ∀ i, (q i).natDegree ≤ D)
      (hr : (emb ∘ q) ⬝ᵥ W = 0) : ∃ f : Fin 3 → Poly, q = f ᵥ* selectors Polynomial.X := by
    induction D using Nat.strong_induction_on generalizing q with
    | h D ih =>
      by_cases hsmall : D ≤ 1
      · exact hbase q (fun i => (hq i).trans hsmall) hr
      let t := q ᵥ* transition (Polynomial.X : Poly)
      have hrel : (emb ∘ t) ⬝ᵥ (twice ∘ W) = 0 := after_transition q hr
      have hsections (r : Fin 2) : ∃ f : Fin 3 → Poly,
          sectionPoly r ∘ t = f ᵥ* selectors Polynomial.X := by
        apply ih ((D+1)/2) (by omega) _ (section_after_transition_degree q D hq r)
        exact section_relation (by decide : 2 ≠ 0) r t W hrel
      choose f hf using hsections
      obtain ⟨g, hg⟩ := sections_recombine (by decide : 2 ≠ 0) t f hf
      refine ⟨g ∘ exchange, sub_eq_zero.mp ?_⟩
      apply vecMul_eq_zero_of_det_ne_zero hdet
      rw [sub_vecMul, undo_transport, ← hg, sub_self]
  have hsections (r : Fin d) : ∃ f : Fin 3 → Poly,
      sectionPoly r ∘ p = f ᵥ* selectors Polynomial.X := by
    let deg : Fin 24 → ℕ := fun i => (sectionPoly r (p i)).natDegree
    have hbound (i : Fin 24) : deg i ≤ Finset.univ.sup deg :=
      Finset.le_sup (f := deg) (Finset.mem_univ i)
    exact hall _ (sectionPoly r ∘ p) hbound (section_relation hd r p W hp)
  choose f hf using hsections
  exact sections_recombine hd p f hf


/-! ## The degree-one coefficient test -/

private def digitSampleArray : ℕ → ℕ → Array ℕ
  | 0, _ => Array.ofFn (digitVector 0)
  | t+1, n =>
    let prev := digitSampleArray t (n/2)
    Array.ofFn ((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      fun i => prev.getD (i : Fin 24).val 0)

private def digitSample (t n : ℕ) (i : Fin 24) : ℕ :=
  (digitSampleArray t n).getD i.val 0

private theorem digitSample_succ (t n : ℕ) :
    digitSample (t+1) n = (if n % 2 = 0 then evenDigit else oddDigit) *ᵥ digitSample t (n/2) := by
  funext i
  simp [digitSample, digitSampleArray, Array.getD]
  rfl

private theorem digitSample_eq (t n : ℕ) (hn : n < 2 ^ t) :
    digitSample t n = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    simp [digitSample, digitSampleArray, Array.getD]
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    rw [digitSample_succ, ih _ hm]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ← digitVector_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h, ← digitVector_odd, show 2*(n/2)+1 = n by omega]

private def testIndex (i : Fin 45) : ℕ :=
  (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,
     25,26,27,28,29,31,32,33,34,36,38,42,44,45,46,64,65,67,68,88] : Fin 45 → ℕ) i

private def rightPivot : Fin 3 → Fin 24 := ![22,8,16]

private def column : Fin 48 ≃ Fin 2 × Fin 24 := (finProdFinEquiv (m := 2) (n := 24)).symm

private def coefficientTest : Matrix (Fin 48) (Fin 48) ℕ :=
  of fun i => Fin.addCases (motive := fun _ => Fin 48 → ℕ)
    (fun i j => if (column j).1.val ≤ testIndex i then
      digitSample 7 (testIndex i - (column j).1.val) (column j).2 else 0)
    (fun i j => if (column j).1 = 1 ∧ (column j).2 = rightPivot i then 1 else 0) i

private theorem testIndex_lt : ∀ i : Fin 45, testIndex i < 2^7 := by decide +kernel

private theorem coefficientTest_entry (i : Fin 45) (j : Fin 48) :
    coefficientTest (Fin.castAdd 3 i) j = if (column j).1.val ≤ testIndex i then
      digitVector (testIndex i - (column j).1.val) (column j).2 else 0 := by
  simp only [coefficientTest, of_apply, Fin.addCases_left]
  split
  · rw [digitSample_eq 7 _ (lt_of_le_of_lt (Nat.sub_le ..) (testIndex_lt i))]
  · rfl

private theorem coeff_mul_degree_one (p : Poly) (hp : p.natDegree ≤ 1)
    (f : Series) (n : ℕ) :
    PowerSeries.coeff n (emb p * f) =
      ∑ j : Fin 2, p.coeff j.val * if j.val ≤ n then PowerSeries.coeff (n-j.val) f else 0 := by
  have hx : emb p = ∑ j : Fin 2, PowerSeries.C (p.coeff j.val) * PowerSeries.X ^ j.val := by
    have h := p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    rw [← Fin.sum_univ_eq_sum_range] at h
    conv_lhs => rw [h]
    simp [emb]
  rw [hx, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem normalized_relation_zero
    (hdet : (coefficientTest.map (Nat.castRingHom ℚ)).det ≠ 0)
    (p : Fin 24 → Poly) (hdegree : ∀ i, (p i).natDegree ≤ 1)
    (hp : (emb ∘ p) ⬝ᵥ W = 0) (hpivot : ∀ i, (p (rightPivot i)).coeff 1 = 0) :
    p = 0 := by
  let A := coefficientTest.map (Nat.castRingHom ℚ)
  let v : Fin 48 → ℚ := fun j => (p (column j).2).coeff (column j).1.val
  have hAv : A *ᵥ v = 0 := by
    funext i
    refine Fin.addCases (m := 45) (n := 3) (fun k => ?_) (fun k => ?_) i
    · have h := congrArg (PowerSeries.coeff (testIndex k)) hp
      simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
        coeff_mul_degree_one _ (hdegree _), W, PowerSeries.coeff_mk] at h
      change (∑ j : Fin 48, (coefficientTest (Fin.castAdd 3 k) j : ℚ) * v j) = 0
      rw [← column.symm.sum_comp]
      simp only [coefficientTest_entry, v, Equiv.apply_symm_apply,
        Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_zero]
      rw [Finset.sum_comm]
      simpa only [mul_comm] using h
    · change (∑ j : Fin 48, (coefficientTest (Fin.natAdd 45 k) j : ℚ) * v j) = 0
      rw [← column.symm.sum_comp]
      simp only [coefficientTest, of_apply, Fin.addCases_right, v, Equiv.apply_symm_apply,
        Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ite_mul, one_mul,
        zero_mul]
      simp [ite_and, hpivot]
  have hv : v = 0 :=
    vecMul_eq_zero_of_det_ne_zero (by rw [det_transpose]; exact hdet : Aᵀ.det ≠ 0)
      (by simpa only [vecMul_transpose] using hAv)
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · have he := congrFun hv (column.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegree i) (by omega))

private theorem pivot_columns : ∀ i j : Fin 3,
    leftSelector i (rightPivot j) = 0 ∧
      rightSelector i (rightPivot j) = if i = j then 1 else 0 := by
  decide +kernel

private theorem base_relations
    (hdet : (coefficientTest.map (Nat.castRingHom ℚ)).det ≠ 0)
    (p : Fin 24 → Poly) (hdegree : ∀ i, (p i).natDegree ≤ 1)
    (hp : (emb ∘ p) ⬝ᵥ W = 0) :
    ∃ f : Fin 3 → Poly, p = f ᵥ* selectors Polynomial.X := by
  let f : Fin 3 → Poly := fun i => Polynomial.C (-(p (rightPivot i)).coeff 1)
  let q := f ᵥ* selectors (Polynomial.X : Poly)
  refine ⟨f, sub_eq_zero.mp (normalized_relation_zero hdet (p-q) ?_ ?_ ?_)⟩
  · intro j
    change (p j - q j).natDegree ≤ 1
    apply (Polynomial.natDegree_sub_le_of_le (hdegree j) (n := 1) ?_).trans (by decide)
    change (∑ i, f i * selectors (Polynomial.X : Poly) i j).natDegree ≤ 1
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    rw [selectors_apply]
    apply Polynomial.natDegree_mul_le_of_le (m := 0) (n := 1)
      (show (f i).natDegree ≤ 0 by simp [f])
    apply (Polynomial.natDegree_sub_le_of_le (m := 0) (n := 1) (by simp) ?_).trans (by decide)
    exact Polynomial.natDegree_mul_le_of_le (n := 0) (by simp) (by simp)
  · have hq := selector_relation f
    change (emb ∘ q) ⬝ᵥ W = 0 at hq
    have he : emb ∘ (p-q) = (emb ∘ p) - (emb ∘ q) := by
      funext i
      exact map_sub emb _ _
    rw [he, sub_dotProduct, hp, hq, sub_zero]
  · intro j
    have hcol (i : Fin 3) : selectors (Polynomial.X : Poly) i (rightPivot j) =
        if i = j then -Polynomial.X else 0 := by
      rw [selectors_apply, (pivot_columns i j).1, (pivot_columns i j).2]
      split <;> simp
    change (p (rightPivot j) - q (rightPivot j)).coeff 1 = 0
    rw [Polynomial.coeff_sub, sub_eq_zero]
    simp [q, vecMul, dotProduct, hcol, mul_ite, f]

private abbrev F := ZMod 101

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def load (n : ℕ) (rows : Array (Array F)) : Matrix (Fin n) (Fin n) F :=
  of fun i j => (rows.getD i.val #[]).getD j.val 0

private theorem det_of_triangular_factors {n : ℕ} {A L U : Matrix (Fin n) (Fin n) F}
    (perm : Equiv.Perm (Fin n)) (v : F)
    (he : A.submatrix perm id = L * U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hv : ((Equiv.Perm.sign perm : ℤˣ) : F) * v =
      (∏ i, L i i) * ∏ i, U i i) :
    A.det = v := by
  have ht := congrArg Matrix.det he
  rw [Matrix.det_permute, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU, ← hv] at ht
  exact mul_left_cancel₀ (by
    change ((↑(Equiv.Perm.sign perm) : ℤ) : F) ≠ 0
    exact (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign perm)).ne_zero) ht


private def rankData : Array (Array F) := #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 0, 0, 0,
    0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
    4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 6, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 5, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 5, 12, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    #[0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    #[0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]

private def rankLower : Array (Array F) := #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 62, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 62, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 81, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 33, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 81, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    54, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 34, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    73, 51, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 92, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 19, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 51, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 62, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    48, 0, 0, 0, 28, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 81, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 51, 67, 0, 0, 1, 12, 0, 0, 0, 0, 1]]

private def rankUpper : Array (Array F) := #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 50, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
    4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    91, 93, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0,
    0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 6, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
    0, 0, 0, 0, 0, 1, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0,
    0, 0, 0, 0, 0, 89, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69,
    35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 66, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 76, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 33, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 92, 94, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 74, 0, 0, 0, 0, 0, 0, 63, 27, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 4, 5, 0, 0, 97, 96, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 55, 0, 0, 95, 46, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 94, 0, 0, 0, 0, 12],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 83],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 96, 0, 0, 12],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 7],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

private def rankPermutation : Equiv.Perm (Fin 48) :=
  Equiv.swap 1 31 *
  Equiv.swap 2 37 *
  Equiv.swap 3 31 *
  Equiv.swap 4 40 *
  Equiv.swap 5 17 *
  Equiv.swap 6 23 *
  Equiv.swap 7 13 *
  Equiv.swap 8 19 *
  Equiv.swap 9 11 *
  Equiv.swap 10 19 *
  Equiv.swap 11 16 *
  Equiv.swap 12 22 *
  Equiv.swap 13 24 *
  Equiv.swap 14 31 *
  Equiv.swap 15 16 *
  Equiv.swap 16 23 *
  Equiv.swap 17 18 *
  Equiv.swap 18 21 *
  Equiv.swap 20 24 *
  Equiv.swap 22 24 *
  Equiv.swap 23 32 *
  Equiv.swap 24 44 *
  Equiv.swap 25 38 *
  Equiv.swap 26 42 *
  Equiv.swap 27 37 *
  Equiv.swap 28 41 *
  Equiv.swap 29 32 *
  Equiv.swap 30 34 *
  Equiv.swap 32 46 *
  Equiv.swap 33 36 *
  Equiv.swap 34 37 *
  Equiv.swap 36 42 *
  Equiv.swap 39 41 *
  Equiv.swap 40 47 *
  Equiv.swap 44 46 *
  Equiv.swap 45 46

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
-- Check the rows of the triangular factorization and its diagonal product.
private theorem rank_det :
    (load 48 rankData).det = 96 := by
  apply det_of_triangular_factors (perm := rankPermutation)
    (L := load 48 rankLower) (U := load 48 rankUpper)
  · have h (i : Fin 48) : ((List.finRange 48).all fun j =>
        decide (((load 48 rankData).submatrix rankPermutation id) i j =
          (load 48 rankLower * load 48 rankUpper) i j)) = true := by
      fin_cases i <;> decide +kernel
    exact Matrix.ext fun i j => of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))
  · decide +kernel
  · decide +kernel
  · rw [show ((Equiv.Perm.sign rankPermutation : ℤˣ) : F) =
      1 by
        simp [rankPermutation, map_mul]]
    cbv



private def samples : Array (Array ℕ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[0, 0, 0, 0, 0, 0, 0, 5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 5, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
  #[0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 9, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 7, 0, 0, 0],
  #[0, 7, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 11, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 9, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 5, 0, 0, 0],
  #[0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 9, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 13, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 15, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 0, 0, 0],
  #[0, 11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 13, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 13, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 11, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 19, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 21, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 13, 0, 0, 0],
  #[0, 13, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18],
  #[0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
-- Apply the digit recurrence to each selected coefficient index.
private theorem samples_correct (n : Fin 89) :
    samples.getD n.val #[] = digitSampleArray 7 n.val := by
  fin_cases n <;> decide +kernel

private def rankTabulated : Matrix (Fin 48) (Fin 48) F :=
  of fun i => Fin.addCases (motive := fun _ => Fin 48 → F)
    (fun i j => if (column j).1.val ≤ testIndex i then
      ((samples.getD (testIndex i - (column j).1.val) #[]).getD (column j).2.val 0 : F)
      else 0)
    (fun i j => if (column j).1 = 1 ∧ (column j).2 = rightPivot i then 1 else 0) i

private theorem rankTabulated_correct : rankTabulated = coefficientTest.map (Nat.castRingHom F) := by
  have hb : ∀ i : Fin 45, testIndex i < 89 := by decide +kernel
  funext i j
  refine Fin.addCases (m := 45) (n := 3) (fun k => ?_) (fun k => ?_) i
  · simp only [rankTabulated, coefficientTest, of_apply, Fin.addCases_left, map_apply]
    split
    · rw [samples_correct (⟨testIndex k - (column j).1.val,
        lt_of_le_of_lt (Nat.sub_le ..) (hb k)⟩ : Fin 89)]
      rfl
    · simp
  · simp only [rankTabulated, coefficientTest, of_apply, Fin.addCases_right, map_apply]
    split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- Compare the augmented coefficient rows with the certificate.
private theorem rankData_correct :
    load 48 rankData = coefficientTest.map (Nat.castRingHom F) := by
  rw [← rankTabulated_correct]
  have h (i : Fin 48) : ((List.finRange 48).all fun j =>
      decide (load 48 rankData i j = rankTabulated i j)) = true := by
    fin_cases i <;> decide +kernel
  funext i j
  exact of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))

private theorem rational_det_of_modular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h : (A.map (Nat.castRingHom F)).det ≠ 0) :
    (A.map (Nat.castRingHom ℚ)).det ≠ 0 := by
  let Z := A.map (Nat.castRingHom ℤ)
  have hc {R : Type} [CommRing R] :
      Z.map (Int.castRingHom R) = A.map (Nat.castRingHom R) := by
    ext i j
    exact Int.cast_natCast _
  intro he
  have hQ : (Int.castRingHom ℚ) Z.det = 0 :=
    (RingHom.map_det (Int.castRingHom ℚ) Z).trans ((congrArg Matrix.det (hc (R := ℚ))).trans he)
  have hZ : Z.det = 0 := Int.cast_eq_zero.mp hQ
  apply h
  calc
    _ = (Z.map (Int.castRingHom F)).det := congrArg Matrix.det (hc (R := F)).symm
    _ = (Int.castRingHom F) Z.det := (RingHom.map_det (Int.castRingHom F) Z).symm
    _ = 0 := by rw [hZ, map_zero]

set_option maxRecDepth 8000 in
private theorem rank_rat_det : (coefficientTest.map (Nat.castRingHom ℚ)).det ≠ 0 := by
  apply rational_det_of_modular
  rw [← rankData_correct, rank_det]
  decide +kernel

private def evenInverseRows : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def evenInverse : Matrix (Fin 24) (Fin 24) ℤ :=
  of fun i j => (evenInverseRows.getD i.val #[]).getD j.val 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
-- Check the inverse of the even block transition.
private theorem even_inverse :
    evenDigit.map (Nat.castRingHom ℤ) * evenInverse = 1 := by
  have h (i : Fin 24) : ((List.finRange 24).all fun j =>
      decide ((evenDigit.map (Nat.castRingHom ℤ) * evenInverse) i j =
        (1 : Matrix (Fin 24) (Fin 24) ℤ) i j)) = true := by
    fin_cases i <;> decide +kernel
  exact Matrix.ext fun i j => of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))

private theorem transition_det : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  let q := Polynomial.evalRingHom (0 : ℚ)
  have hQ : (transition (Polynomial.X : Poly)).map q = transition (0 : ℚ) := by
    rw [map_transition]
    simp [q]
  have hI := congrArg (fun m : Matrix (Fin 24) (Fin 24) ℤ => m.map (Int.castRingHom ℚ))
    even_inverse
  have hI' : transition (0 : ℚ) * evenInverse.map (Int.castRingHom ℚ) = 1 := by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hI
    have hc : (evenDigit.map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ) =
        transition (0 : ℚ) := by
      ext i j
      simp [transition_apply]
    rwa [hc] at hI
  intro h
  have hz : (transition (0 : ℚ)).det = 0 := by
    rw [← hQ]
    change (q.mapMatrix (transition Polynomial.X)).det = 0
    rw [← RingHom.map_det, h, map_zero]
  have hh := congrArg Matrix.det hI'
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hh
  exact zero_ne_one hh

/-- The three selector rows generate every polynomial relation, including at any common dilation. -/
theorem polynomial_relations (d : ℕ) (hd : d ≠ 0) (p : Fin 24 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (expand d hd ∘ W) = 0) :
    ∃ f : Fin 3 → Poly, p = f ᵥ* selectors (Polynomial.X^d) :=
  relations_of_degree_one transition_det (base_relations rank_rat_det) d hd p hp


end D5.S1.Recurrence.DingDualIndicator.ASix
