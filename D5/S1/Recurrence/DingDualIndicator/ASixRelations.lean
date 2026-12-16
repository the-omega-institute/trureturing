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

set_option maxHeartbeats 600000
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
theorem relations_of_degree_one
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

end D5.S1.Recurrence.DingDualIndicator.ASix
