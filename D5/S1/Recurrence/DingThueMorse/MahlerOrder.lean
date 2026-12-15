/- GID: D5/S1/Recurrence/DingThueMorse/MahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingThueMorse/MahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: The Thue-Morse-coupled Stern sequence and its homogeneous 2-Mahler equation. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder
import D5.S1.Words.ThueMorseDyadic

/-!
The recurrence is (11.3) of Ding, arXiv:2612.17056v2. Its five digit
coordinates satisfy a first-order matrix equation with one polynomial row relation.
-/

open scoped BigOperators Matrix

namespace D5.S1.Recurrence.DingThueMorse

open Matrix
open D5.S1.Words.Complexity (thueMorse thueMorse_two_mul thueMorse_two_mul_add_one)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

/-- Ding's Thue–Morse-coupled Stern sequence, with self-referential parity. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    if (n+2) % 2 = 0 then stern ((n+2)/2)
    else
      let m := (n+2)/2
      stern m + 2 * stern (m + stern m % 2) + 1
termination_by n => n
decreasing_by all_goals omega

private theorem stern_even (n : ℕ) : stern (2*n) = stern n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [show 2*(m+1) = 2*m+2 by omega, stern.eq_3, ite_eq_left (by omega)]
    congr 1
    omega

private theorem stern_odd (n : ℕ) :
    stern (2*n+1) = stern n + 2 * stern (n + stern n % 2) + 1 := by
  cases n with
  | zero => exact (by decide +kernel)
  | succ m =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, stern.eq_3, ite_eq_right (by omega)]
    rw [show (2*m+1+2)/2 = m+1 by omega]

private theorem stern_parity (n : ℕ) : stern n % 2 = (thueMorse n).toNat := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      decide +kernel
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rw [stern_even, thueMorse_two_mul, ih m (by omega)]
    · rw [stern_odd, thueMorse_two_mul_add_one]
      have hm := ih m (by omega)
      cases hb : thueMorse m <;> rw [hb] at hm <;>
        simp [Bool.toNat] at hm ⊢ <;> omega

/-- The ordinary rational series of Ding's Thue–Morse-coupled Stern sequence. -/
noncomputable def thueMorseSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (stern n : ℚ)

private def evenDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1,0,0,0,0; 0,0,1,0,0; 0,-2,3,0,0;
     -3/2,-3/2,9/2,-1,1/2; -3,0,6,-4,2]

private def oddDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,1,0,0,0; 0,0,0,1,0; 0,0,0,0,1; 0,0,-1,1,1; -3,0,1,3,0]

private def stateIndex : Fin 5 → ℕ × ℕ := ![(0,0), (1,1), (2,1), (2,3), (3,5)]

private def state (n : ℕ) (i : Fin 5) : ℚ :=
  stern (2^(stateIndex i).1 * n + (stateIndex i).2)

private def endpoints (n : ℕ) : Fin 3 → ℚ := ![stern n, stern (n+1), 1]

/-- Affine coefficients in the two endpoint values and the constant 1. -/
private def affine (b : Bool) : ℕ → ℕ → Fin 3 → ℚ
  | 0, j => if j = 0 then ![1,0,0] else ![0,1,0]
  | h+1, j =>
    let u := j/2
    if j % 2 = 0 then affine b h u
    else affine b h u + 2 • affine b h (u + (Bool.xor b (thueMorse u)).toNat) + ![0,0,1]

private theorem affine_eq (n h j : ℕ) (hj : j ≤ 2 ^ h) :
    affine (thueMorse n) h j ⬝ᵥ endpoints n = (stern (n * 2^h + j) : ℚ) := by
  induction h generalizing j with
  | zero =>
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp [affine, endpoints, dotProduct, Fin.sum_univ_succ]
  | succ h ih =>
    have hbound : j ≤ 2 * 2^h := by simpa [pow_succ, mul_comm] using hj
    obtain ⟨u, rfl | rfl⟩ := j.even_or_odd'
    · rw [affine, ite_eq_left (by omega), show (2*u)/2 = u by omega,
        show n * 2^(h+1) + 2*u = 2*(n * 2^h + u) by rw [pow_succ]; ring,
        stern_even]
      exact ih u (by omega)
    · have hu : u < 2^h := by omega
      let c := (Bool.xor (thueMorse n) (thueMorse u)).toNat
      have hc : c ≤ 1 := by unfold c; cases Bool.xor (thueMorse n) (thueMorse u) <;> decide
      have hp : stern (n * 2^h + u) % 2 = c := by
        rw [stern_parity, D5.S1.Words.ThueMorseDyadic.dyadic_block _ _ _ hu]
      rw [affine, ite_eq_right (by omega), show (2*u+1)/2 = u by omega]
      change (affine (thueMorse n) h u + 2 • affine (thueMorse n) h (u+c) +
        ![0,0,1]) ⬝ᵥ endpoints n = _
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, ih u (by omega),
        ih (u+c) (by omega),
        show n * 2^(h+1) + (2*u+1) = 2*(n * 2^h + u)+1 by rw [pow_succ]; ring,
        stern_odd, hp]
      simp [endpoints, dotProduct, Fin.sum_univ_succ, add_assoc]

private def stateRows (b : Bool) (k d : ℕ) : Matrix (Fin 5) (Fin 3) ℚ :=
  of fun i => affine b ((stateIndex i).1 + k) (2^(stateIndex i).1 * d + (stateIndex i).2)

private theorem stateRows_eq (n k d : ℕ)
    (hb : ∀ i : Fin 5, 2^(stateIndex i).1 * d + (stateIndex i).2 ≤ 2^((stateIndex i).1 + k)) :
    stateRows (thueMorse n) k d *ᵥ endpoints n = state (2^k*n+d) := by
  funext i
  simp only [mulVec, stateRows, of_apply, state]
  rw [affine_eq n _ _ (hb i), pow_add]
  congr 2
  ring

private theorem state_zero : state 0 = ![0,1,1,4,10] := by
  decide +kernel

private theorem state_even (n : ℕ) : state (2*n) = evenDigit *ᵥ state n := by
  have hen := stateRows_eq n 1 0 (by decide +kernel)
  have hpar := stateRows_eq n 0 0 (by decide +kernel)
  simp only [pow_one, pow_zero, one_mul, add_zero] at hen hpar
  have ht (b : Bool) : stateRows b 1 0 = evenDigit * stateRows b 0 0 := by
    cases b <;> decide +kernel
  rw [← hen, ← hpar, ht, mulVec_mulVec]

private theorem state_odd (n : ℕ) : state (2*n+1) = oddDigit *ᵥ state n := by
  have hod := stateRows_eq n 1 1 (by decide +kernel)
  have hpar := stateRows_eq n 0 0 (by decide +kernel)
  simp only [pow_one, pow_zero, one_mul, add_zero] at hod hpar
  have ht (b : Bool) : stateRows b 1 1 = oddDigit * stateRows b 0 0 := by
    cases b <;> decide +kernel
  rw [← hod, ← hpar, ht, mulVec_mulVec]

/-! ## Formal series and the invariant row -/

open private emb expand twice dilate dilate_succ dilate_X eq_zero_of_expand_eq_self
  sectionPoly coeff_sectionPoly section_decomposition section_relation
  vecMul_eq_zero_of_det_ne_zero
  from D5.S1.Recurrence.DingDualIndicator.MahlerOrder

private def transition {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    Matrix (Fin 5) (Fin 5) R :=
  evenDigit.map (algebraMap ℚ R) + x • oddDigit.map (algebraMap ℚ R)

private theorem map_transition {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R) :
    (transition x).map f = transition (f x) := by
  funext i j
  simp [transition, smul_eq_mul]

private noncomputable def V (i : Fin 5) : Series :=
  PowerSeries.mk fun n => state n i

private theorem coeff_transition (i j : Fin 5) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * f) =
      evenDigit i j * PowerSeries.coeff n f +
        oddDigit i j * PowerSeries.coeff n (PowerSeries.X * f) := by
  change PowerSeries.coeff n ((PowerSeries.C (evenDigit i j) +
    PowerSeries.X * PowerSeries.C (oddDigit i j)) * f) = _
  rw [add_mul, mul_comm PowerSeries.X (PowerSeries.C (oddDigit i j)),
    mul_assoc (PowerSeries.C (oddDigit i j)) PowerSeries.X]
  simp

private theorem V_recurrence :
    V = transition (PowerSeries.X : Series) *ᵥ (twice ∘ V) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, coeff_transition, V, PowerSeries.coeff_mk,
    Function.comp_apply]
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have hz (j : Fin 5) : PowerSeries.coeff (2*m)
        (PowerSeries.X * twice (PowerSeries.mk fun n => state n j)) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by omega, PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hz, mul_zero, add_zero, expand, twice, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_mk]
    exact congrFun (state_even m) i
  · have hz (j : Fin 5) : PowerSeries.coeff (2*m+1)
        (twice (PowerSeries.mk fun n => state n j)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hz, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul, expand, twice,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    exact congrFun (state_odd m) i

private def constantRow : Fin 5 → ℚ := ![4,0,0,0,0]

private def linearRow : Fin 5 → ℚ := ![-3,-3,5,-4,1]

private def generator {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) : Fin 5 → R :=
  (algebraMap ℚ R ∘ constantRow) + x • (algebraMap ℚ R ∘ linearRow)

private theorem map_generator {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R) :
    f ∘ generator x = generator (f x) := by
  funext i
  simp [generator, smul_eq_mul]

private theorem generator_transition {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    generator x ᵥ* transition x = generator (x^2) := by
  have h₀ : constantRow ᵥ* evenDigit = constantRow := by decide +kernel
  have h₁ : linearRow ᵥ* evenDigit + constantRow ᵥ* oddDigit = 0 := by decide +kernel
  have h₂ : linearRow ᵥ* oddDigit = linearRow := by decide +kernel
  let f := algebraMap ℚ R
  have mapRow (p : Fin 5 → ℚ) (M : Matrix (Fin 5) (Fin 5) ℚ) :
      (f ∘ p) ᵥ* M.map f = f ∘ (p ᵥ* M) := by
    funext i
    exact (RingHom.map_vecMul f M p i).symm
  have hz : f ∘ (linearRow ᵥ* evenDigit) + f ∘ (constantRow ᵥ* oddDigit) = 0 := by
    funext i
    change f _ + f _ = 0
    rw [← map_add, ← Pi.add_apply, h₁, Pi.zero_apply, map_zero]
  change ((f ∘ constantRow) + x • (f ∘ linearRow)) ᵥ*
    (evenDigit.map f + x • oddDigit.map f) = (f ∘ constantRow) + x^2 • (f ∘ linearRow)
  simp only [add_vecMul, vecMul_add, smul_vecMul, vecMul_smul, smul_add,
    smul_smul, ← pow_two, mapRow, h₀, h₂]
  rw [add_assoc, ← add_assoc (x • _) (x • _) _, ← smul_add, hz, smul_zero, zero_add]

private noncomputable abbrev embedAlg : Poly →ₐ[ℚ] Series := Polynomial.coeToPowerSeries.algHom ℚ

private theorem embedAlg_apply (p : Poly) : embedAlg p = emb p := by
  simp [embedAlg, Polynomial.coeToPowerSeries.algHom_apply]

private theorem emb_X : emb Polynomial.X = PowerSeries.X := Polynomial.coe_X

private noncomputable abbrev r : Fin 5 → Poly := generator Polynomial.X

private theorem map_generator_series (x : Poly) :
    emb ∘ generator x = generator (emb x) := by
  simpa only [Function.comp_def, embedAlg_apply] using (map_generator embedAlg x)

private theorem r_relation : (emb ∘ r) ⬝ᵥ V = 0 := by
  have hr := map_generator_series (Polynomial.X : Poly)
  rw [emb_X] at hr
  rw [hr]
  apply eq_zero_of_expand_eq_self
  · conv_lhs => rw [V_recurrence]
    rw [dotProduct_mulVec, generator_transition]
    change _ = twice.toRingHom (_ ⬝ᵥ _)
    rw [RingHom.map_dotProduct]
    change _ = (twice ∘ generator (PowerSeries.X : Series)) ⬝ᵥ (twice ∘ V)
    rw [map_generator, show twice (PowerSeries.X : Series) = PowerSeries.X^2 from
      PowerSeries.expand_X ..]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [RingHom.map_dotProduct]
    have hg : PowerSeries.constantCoeff ∘ generator (PowerSeries.X : Series) = constantRow := by
      funext i
      simp [generator, smul_eq_mul]
    rw [hg]
    have hz : PowerSeries.constantCoeff ∘ V = state 0 := by
      funext i
      simp [V]
    rw [hz, state_zero]
    decide +kernel

/-! ## The degree-one coefficient test -/

private theorem linear_degree (a b : ℚ) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  have h : (Polynomial.X * Polynomial.C b).natDegree ≤ 1 + 0 :=
    Polynomial.natDegree_mul_le_of_le (by simp) (by simp)
  simpa using (Polynomial.natDegree_add_le_of_le (m := 0) (n := 1) (by simp :
    (Polynomial.C a).natDegree ≤ 0) (by simpa using h))

private theorem r_degree (i : Fin 5) : (r i).natDegree ≤ 1 :=
  linear_degree _ _

private theorem r_last : r 4 = Polynomial.X := by
  simp [generator, constantRow, linearRow, smul_eq_mul]

private theorem transition_degree (i j : Fin 5) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 :=
  linear_degree _ _

private def coefficientColumn : Fin 10 ≃ Fin 2 × Fin 5 :=
  (finProdFinEquiv (m := 2) (n := 5)).symm

private def coefficientTest : Matrix (Fin 9) (Fin 10) ℚ :=
  of fun i j =>
    let (d, k) := coefficientColumn j
    if d.val ≤ i.val then state (i.val-d.val) k else 0

private def firstNine : Matrix (Fin 9) (Fin 9) ℚ :=
  coefficientTest.submatrix id Fin.castSucc

set_option maxRecDepth 10000 in
private theorem firstNine_det : firstNine.det = 75396096 := by
  rw [← Matrix.ofArray_ofFn firstNine, BirdDet.det_eq_birdDet]
  decide +kernel

private theorem coeff_poly_mul_of_degree_le_one (p : Poly) (hp : p.natDegree ≤ 1)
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

private theorem bounded_relation_zero (p : Fin 5 → Poly)
    (hdeg : ∀ i, (p i).natDegree ≤ 1) (hlast : (p 4).coeff 1 = 0)
    (hp : (emb ∘ p) ⬝ᵥ V = 0) : p = 0 := by
  let v : Fin 10 → ℚ :=
    fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hvlast : v (Fin.last 9) = 0 := hlast
  have hp' (i : Fin 9) : (∑ j : Fin 10, coefficientTest i j * v j) = 0 := by
    have h := congrArg (PowerSeries.coeff i.val) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      coeff_poly_mul_of_degree_le_one _ (hdeg _), V, PowerSeries.coeff_mk] at h
    simp only [coefficientTest, of_apply, v]
    rw [← coefficientColumn.symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, mul_comm (ite _ _ _) (_ : ℚ)]
    rw [Finset.sum_comm]
    exact h
  have hv : firstNine *ᵥ (v ∘ Fin.castSucc) = 0 := by
    funext i
    have h := hp' i
    rw [Fin.sum_univ_castSucc, hvlast, mul_zero, add_zero] at h
    exact h
  have hnonzero : firstNineᵀ.det ≠ 0 := by rw [det_transpose, firstNine_det]; norm_num
  have hfirst := vecMul_eq_zero_of_det_ne_zero hnonzero
    (by simpa only [vecMul_transpose] using hv)
  have hall : v = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hvlast
    · exact congrFun hfirst i
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · have he := congrFun hall (coefficientColumn.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by specialize hdeg i; omega)

private theorem bounded_relation (p : Fin 5 → Poly)
    (hdeg : ∀ i, (p i).natDegree ≤ 1) (hp : (emb ∘ p) ⬝ᵥ V = 0) :
    ∃ a : Poly, p = a • r := by
  let c := Polynomial.C ((p 4).coeff 1)
  refine ⟨c, ?_⟩
  apply sub_eq_zero.mp
  apply bounded_relation_zero
  · intro i
    have h : (c * r i).natDegree ≤ 0 + 1 :=
      Polynomial.natDegree_mul_le_of_le (by simp [c]) (r_degree i)
    simpa using Polynomial.natDegree_sub_le_of_le (hdeg i) (by simpa using h :
      (c * r i).natDegree ≤ 1)
  · change (p 4 - c * r 4).coeff 1 = 0
    rw [r_last]
    simp [c]
  · have h : emb ∘ (p - c • r) = (emb ∘ p) - emb c • (emb ∘ r) := by
      funext i
      simp [smul_eq_mul]
    rw [h, sub_dotProduct, smul_dotProduct, hp, r_relation, smul_zero, sub_zero]

/-! ## Cartier descent and substitution -/

private theorem transition_one_det : (transition (1 : ℚ)).det = 16 := by
  rw [← Matrix.ofArray_ofFn (transition (1 : ℚ)), BirdDet.det_eq_birdDet]
  decide +kernel

private theorem transition_det_nonzero : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  intro h
  let f : Poly →ₐ[ℚ] ℚ := Polynomial.aeval 1
  have he := congrArg f h
  change f.toRingHom _ = f.toRingHom 0 at he
  rw [RingHom.map_det, map_zero] at he
  change ((transition (Polynomial.X : Poly)).map f).det = 0 at he
  rw [map_transition, show f Polynomial.X = 1 from Polynomial.aeval_X _, transition_one_det] at he
  norm_num at he

private theorem map_transition_series (x : Poly) :
    (transition x).map emb = transition (emb x) := by
  funext i j
  simpa only [Matrix.map_apply, embedAlg_apply] using
    congrFun (congrFun (map_transition embedAlg x) i) j

private theorem relation_after_transition (p : Fin 5 → Poly) (hp : (emb ∘ p) ⬝ᵥ V = 0) :
    (emb ∘ (p ᵥ* transition (Polynomial.X : Poly))) ⬝ᵥ (twice ∘ V) = 0 := by
  have hm : emb ∘ (p ᵥ* transition (Polynomial.X : Poly)) =
      (emb ∘ p) ᵥ* transition (PowerSeries.X : Series) := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_transition_series, emb_X]
  rw [hm, ← dotProduct_mulVec, ← V_recurrence]
  exact hp

private theorem section_degree (d : Fin 2) (p : Poly) (D : ℕ) (hp : p.natDegree ≤ D + 1) :
    (sectionPoly d p).natDegree ≤ (D + 1)/2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sectionPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

private theorem embed_expandPoly (d : ℕ) (hd : d ≠ 0) (p : Poly) :
    emb (Polynomial.expand ℚ d p) = expand d hd (emb p) := by
  ext n
  simp [emb, expand, PowerSeries.coeff_expand, Polynomial.coeff_expand (Nat.pos_of_ne_zero hd)]

private theorem section_decomposition_poly {d : ℕ} (hd : d ≠ 0) (p : Poly) :
    p = ∑ j : Fin d, Polynomial.X^j.val * Polynomial.expand ℚ d (sectionPoly j p) := by
  apply Polynomial.coe_injective ℚ
  change emb p = emb _
  simp only [map_sum, map_mul, map_pow, emb_X, embed_expandPoly d hd]
  exact section_decomposition hd p

private theorem recombine_relation {d : ℕ} (hd : d ≠ 0) (q : Fin 5 → Poly)
    (h : ∀ j : Fin d, ∃ a : Poly, sectionPoly j ∘ q = a • r) :
    ∃ a : Poly, q = a • generator (Polynomial.X^d : Poly) := by
  choose a ha using h
  refine ⟨∑ j : Fin d, Polynomial.X^j.val * Polynomial.expand ℚ d (a j), ?_⟩
  have hr : Polynomial.expand ℚ d ∘ r = generator (Polynomial.X^d : Poly) := by
    rw [map_generator, Polynomial.expand_X]
  funext i
  rw [section_decomposition_poly hd (q i)]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (ha j) i
  change sectionPoly j (q i) = a j * r i at he
  rw [he, map_mul, mul_assoc, ← congrFun hr i]
  rfl

private theorem polynomial_relation (p : Fin 5 → Poly) (hp : (emb ∘ p) ⬝ᵥ V = 0) :
    ∃ a : Poly, p = a • r := by
  suffices hb : ∀ (D : ℕ) (q : Fin 5 → Poly), (∀ i, (q i).natDegree ≤ D) →
      (emb ∘ q) ⬝ᵥ V = 0 → ∃ a : Poly, q = a • r by
    exact hb (∑ i : Fin 5, (p i).natDegree) p
      (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (p j).natDegree)
        (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro q hdeg hq
    by_cases hD : D ≤ 1
    · exact bounded_relation q (fun i => (hdeg i).trans hD) hq
    let u := q ᵥ* transition (Polynomial.X : Poly)
    have hu (i : Fin 5) : (u i).natDegree ≤ D + 1 := by
      change (∑ j : Fin 5, q j * transition (Polynomial.X : Poly) j i).natDegree ≤ D + 1
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hdeg j) (transition_degree j i)
    have hsec (j : Fin 2) : ∃ a : Poly, sectionPoly j ∘ u = a • r :=
      ih ((D + 1)/2) (by omega) _ (fun i => section_degree j _ _ (hu i))
        (section_relation (by decide) j u V (relation_after_transition q hq))
    obtain ⟨a, ha⟩ := recombine_relation (by decide) u hsec
    refine ⟨a, sub_eq_zero.mp (vecMul_eq_zero_of_det_ne_zero transition_det_nonzero ?_)⟩
    rw [sub_vecMul, smul_vecMul, generator_transition, ← ha, sub_self]

private theorem dilated_relation (s : ℕ) (p : Fin 5 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (dilate s ∘ V) = 0) :
    ∃ a : Poly, p = a • generator (Polynomial.X^(2^s) : Poly) := by
  have hd : 2^s ≠ 0 := pow_ne_zero _ (by decide)
  exact recombine_relation hd p fun j => polynomial_relation _
    (section_relation hd j p V hp)

/-! ## Observation rows at a common substitution level -/

private def outputRow {R : Type*} [Zero R] [One R] : Fin 5 → R := ![1,0,0,0,0]

private def observation {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (s : ℕ) → Matrix (Fin (s + 1)) (Fin 5) R
  | 0 => of fun _ => outputRow
  | s+1 => of <| Fin.snoc (fun i => observation x s i ᵥ* transition (x^(2^s))) outputRow

private theorem map_outputRow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ (outputRow : Fin 5 → R) = outputRow := by
  funext i
  fin_cases i <;> simp [outputRow]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R) (s : ℕ) :
    (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    exact congrFun (map_outputRow f.toRingHom) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_last]
      exact congrFun (map_outputRow f.toRingHom) j
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_castSucc]
      change f.toRingHom ((observation x s k ᵥ* transition (x^(2^s))) j) = _
      rw [RingHom.map_vecMul]
      have ht : (transition (x^(2^s))).map f.toRingHom = transition ((f x)^(2^s)) := by
        change (transition (x^(2^s))).map f = _
        rw [map_transition, map_pow]
      rw [ht]
      exact congrArg (fun A : Matrix (Fin (s + 1)) (Fin 5) S => (A k ᵥ* _) j) ih

private theorem dilate_V (s : ℕ) : dilate s ∘ V =
    transition ((PowerSeries.X : Series)^(2^s)) *ᵥ (dilate (s + 1) ∘ V) := by
  funext i
  change (dilate s).toRingHom (V i) = _
  conv_lhs => rw [V_recurrence]
  rw [RingHom.map_mulVec]
  have ht : (transition (PowerSeries.X : Series)).map (dilate s).toRingHom =
      transition ((PowerSeries.X : Series)^(2^s)) := by
    change (transition (PowerSeries.X : Series)).map (dilate s) = _
    rw [map_transition, dilate_X]
  have h : (dilate s).toRingHom ∘ (twice ∘ V) = dilate (s + 1) ∘ V :=
    funext fun j => (dilate_succ s (V j)).symm
  rw [ht, h]

private theorem dilate_output (s : ℕ) :
    dilate s thueMorseSeries = outputRow ⬝ᵥ (dilate s ∘ V) := by
  have hf : thueMorseSeries = V 0 := by
    ext n
    simp [thueMorseSeries, V, state, stateIndex]
  rw [hf]
  simp [outputRow, dotProduct, Fin.sum_univ_succ]

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val thueMorseSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ V) := by
  induction s with
  | zero =>
    have hi : i.val = 0 := Nat.lt_succ_iff.mp i.isLt |> Nat.eq_zero_of_le_zero
    rw [hi]
    exact dilate_output 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hrow :
          observation (PowerSeries.X : Series) (s + 1) (Fin.last (s + 1)) = outputRow := by
        change Fin.snoc (α := fun _ => Fin 5 → Series)
          (fun i => observation (PowerSeries.X : Series) s i ᵥ*
          transition (PowerSeries.X^(2^s))) outputRow (Fin.last (s + 1)) = outputRow
        rw [Fin.snoc_last]
      rw [hrow, Fin.val_last]
      exact dilate_output (s + 1)
    · have hrow : observation (PowerSeries.X : Series) (s + 1) k.castSucc =
          observation (PowerSeries.X : Series) s k ᵥ* transition (PowerSeries.X^(2^s)) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, ih k, hrow]
      conv_lhs => rw [dilate_V s]
      rw [dotProduct_mulVec]

private theorem scalar_relation (s : ℕ) (p : Fin (s + 1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val thueMorseSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ V) := by
  have hm : (observation (Polynomial.X : Poly) s).map emb =
      observation (PowerSeries.X : Series) s := by
    funext i j
    simpa only [Matrix.map_apply, embedAlg_apply, emb_X] using
      congrFun (congrFun (map_observation embedAlg Polynomial.X s) i) j
  have hp : emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s) =
      (emb ∘ p) ᵥ* observation (PowerSeries.X : Series) s := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, hm]
  rw [hp, ← dotProduct_mulVec]
  congr 1
  exact funext (observation_series s)

private def augmented {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    Matrix (Fin (s+2)) (Fin 5) R :=
  of <| Fin.snoc (observation x s) (generator (x^(2^s)))

private theorem augmented_last {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    augmented x s (Fin.last (s + 1)) = generator (x^(2^s)) := by
  change Fin.snoc (α := fun _ => Fin 5 → R) (fun i => observation x s i)
    (generator (x^(2^s))) (Fin.last (s + 1)) = _
  rw [Fin.snoc_last]

private theorem augmented_castSucc {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (s : ℕ) (i : Fin (s + 1)) : augmented x s i.castSucc = observation x s i := by
  change Fin.snoc (α := fun _ => Fin 5 → R) (fun i => observation x s i)
    (generator (x^(2^s))) i.castSucc = _
  rw [Fin.snoc_castSucc]

private theorem vecMul_augmented {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (s : ℕ) (p : Fin (s + 2) → R) :
    p ᵥ* augmented x s = (p ∘ Fin.castSucc) ᵥ* observation x s +
      p (Fin.last (s + 1)) • generator (x^(2^s)) := by
  funext j
  change (∑ i, p i * augmented x s i j) =
    (∑ i : Fin (s + 1), p i.castSucc * observation x s i j) +
      p (Fin.last (s + 1)) * generator (x^(2^s)) j
  rw [Fin.sum_univ_castSucc]
  simp only [augmented_last, augmented_castSucc]

private theorem map_augmented {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R) (s : ℕ) :
    (augmented x s).map f = augmented (f x) s := by
  funext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Matrix.map_apply, augmented_last]
    rw [← map_pow]
    exact congrFun (map_generator f (x^(2^s))) j
  · simp only [Matrix.map_apply, augmented_castSucc]
    exact congrFun (congrFun (map_observation f x s) k) j

private theorem augmented_three_one_det : (augmented (1 : ℚ) 3).det = 16 := by
  rw [← Matrix.ofArray_ofFn (augmented (1 : ℚ) 3), BirdDet.det_eq_birdDet]
  decide +kernel

private theorem augmented_three_det_nonzero : (augmented (Polynomial.X : Poly) 3).det ≠ 0 := by
  intro h
  let f : Poly →ₐ[ℚ] ℚ := Polynomial.aeval 1
  have he := congrArg f h
  change f.toRingHom _ = f.toRingHom 0 at he
  rw [RingHom.map_det, map_zero] at he
  change ((augmented (Polynomial.X : Poly) 3).map f).det = 0 at he
  rw [map_augmented, show f Polynomial.X = 1 from Polynomial.aeval_X _,
    augmented_three_one_det] at he
  norm_num at he

private theorem independent_observations (p : Fin 4 → Poly)
    (h : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val thueMorseSeries) = 0) : p = 0 := by
  rw [scalar_relation] at h
  obtain ⟨a, ha⟩ := dilated_relation 3 _ h
  have haug : Fin.snoc p (-a) ᵥ* augmented (Polynomial.X : Poly) 3 = 0 := by
    rw [vecMul_augmented]
    have hprefix : Fin.snoc p (-a) ∘ Fin.castSucc = p := by
      funext i
      exact Fin.snoc_castSucc ..
    rw [hprefix, Fin.snoc_last, ha, neg_smul, add_neg_cancel]
  have hz := vecMul_eq_zero_of_det_ne_zero augmented_three_det_nonzero haug
  funext i
  simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun hz i.castSucc

open D5.S1.Recurrence.DingDualIndicator (HasHomogeneousMahlerOrder homogeneousMahlerOrders)

private theorem no_order_lt_four (k : ℕ) (hk : k < 4)
    (h : HasHomogeneousMahlerOrder thueMorseSeries k) : False := by
  obtain ⟨p, hlast, hp⟩ := h
  let q : Fin 4 → Poly := fun i => if hi : i.val < k+1 then p ⟨i.val, hi⟩ else 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val thueMorseSeries) = 0 := by
    let e : Fin (k+1) ↪ Fin 4 := Fin.castLEEmb (by omega)
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have hle (i : Fin (k+1)) : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      simpa [q, e, emb, dilate, expand, hle] using hp
    · intro i _ hi
      have hlt : ¬ i.val < k+1 := by
        intro h
        apply hi
        exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [q, show ¬ i.val ≤ k by omega, emb]
  have hzero := congrFun (independent_observations q hq) (⟨k, hk⟩ : Fin 4)
  apply hlast
  simpa [q, Fin.last] using hzero

/-! ## The order-four cofactor equation -/

private def paddedAugmented {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    Matrix (Fin 6) (Fin 6) R :=
  of fun i => Fin.cons 0 (augmented x 4 i)

private noncomputable def cofactorRow : Fin 6 → Poly :=
  (paddedAugmented (Polynomial.X : Poly)).adjugate 0

/-- The five signed maximal minors attached to the observation rows at level four. -/
noncomputable def thueMorseOperator : Fin 5 → Polynomial ℚ :=
  cofactorRow ∘ Fin.castSucc

private theorem generator_dilated_relation (s : ℕ) :
    (emb ∘ generator (Polynomial.X^(2^s) : Poly)) ⬝ᵥ (dilate s ∘ V) = 0 := by
  have h := congrArg (dilate s).toRingHom r_relation
  rw [RingHom.map_dotProduct, map_zero] at h
  change (dilate s ∘ (emb ∘ r)) ⬝ᵥ (dilate s ∘ V) = 0 at h
  rw [map_generator_series, map_pow, emb_X]
  rw [map_generator_series, emb_X, map_generator, dilate_X] at h
  exact h

private theorem cofactor_mul_augmented :
    cofactorRow ᵥ* augmented (Polynomial.X : Poly) 4 = 0 := by
  let M := paddedAugmented (Polynomial.X : Poly)
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; rfl)
  have h := Matrix.adjugate_mul M
  rw [hdet, zero_smul] at h
  funext j
  exact congrFun (congrFun h 0) j.succ

private theorem observation_prefix_of_augmented_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (s : ℕ) (p : Fin (s + 2) → R) (hp : p ᵥ* augmented x s = 0) :
    (p ∘ Fin.castSucc) ᵥ* observation x s =
      -p (Fin.last (s + 1)) • generator (x^(2^s)) := by
  rw [vecMul_augmented x s p] at hp
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hp

set_option maxRecDepth 12000 in
-- The specialized row identity compares the recursive observation and augmented matrices.
private theorem operator_row :
    thueMorseOperator ᵥ* observation (Polynomial.X : Poly) 4 =
      -cofactorRow (Fin.last 5) • generator (Polynomial.X^(2^4) : Poly) :=
  observation_prefix_of_augmented_zero Polynomial.X 4 cofactorRow cofactor_mul_augmented

private theorem operator_relation :
    (emb ∘ thueMorseOperator) ⬝ᵥ (fun i => dilate i.val thueMorseSeries) = 0 := by
  rw [scalar_relation, operator_row]
  have h (c : Poly) (p : Fin 5 → Poly) : emb ∘ (c • p) = emb c • (emb ∘ p) := by
    funext i
    simp [smul_eq_mul]
  rw [h, smul_dotProduct, generator_dilated_relation, smul_zero]

private theorem leadingMinor_at_one :
    ((augmented (1 : ℚ) 4).submatrix (4 : Fin 6).succAbove id).det = 256 := by
  rw [← Matrix.ofArray_ofFn ((augmented (1 : ℚ) 4).submatrix (4 : Fin 6).succAbove id),
    BirdDet.det_eq_birdDet]
  decide +kernel

private theorem operator_last_at_one : (thueMorseOperator (Fin.last 4)).eval 1 = 256 := by
  change ((paddedAugmented (Polynomial.X : Poly)).adjugate 0 (Fin.last 4).castSucc).eval 1 = _
  rw [adjugate_fin_succ_eq_det_submatrix]
  have hs : (paddedAugmented (Polynomial.X : Poly)).submatrix
      (Fin.last 4).castSucc.succAbove (0 : Fin 6).succAbove =
      (augmented (Polynomial.X : Poly) 4).submatrix (4 : Fin 6).succAbove id := by
    funext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero,
      paddedAugmented, of_apply, Fin.cons_succ, id_eq]
    rfl
  rw [hs]
  norm_num only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, add_zero, neg_pow,
    Even.neg_pow (by decide : Even 4), one_pow, one_mul]
  let f : Poly →ₐ[ℚ] ℚ := Polynomial.aeval 1
  change f.toRingHom _ = _
  rw [RingHom.map_det]
  change (((augmented (Polynomial.X : Poly) 4).submatrix (4 : Fin 6).succAbove id).map f).det = _
  rw [← Matrix.submatrix_map, map_augmented, show f Polynomial.X = 1 from Polynomial.aeval_X _,
    leadingMinor_at_one]

private theorem order_four : HasHomogeneousMahlerOrder thueMorseSeries 4 := by
  refine ⟨thueMorseOperator, ?_, ?_⟩
  · intro h
    have he := operator_last_at_one
    rw [h, Polynomial.eval_zero] at he
    norm_num at he
  · simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
      using operator_relation

/-- Four is attained and every smaller homogeneous order is excluded. -/
theorem ding_q5_thue_morse : IsLeast (homogeneousMahlerOrders thueMorseSeries) 4 := by
  refine ⟨order_four, ?_⟩
  intro k hk
  by_contra! h
  exact no_order_lt_four k h hk

end D5.S1.Recurrence.DingThueMorse
