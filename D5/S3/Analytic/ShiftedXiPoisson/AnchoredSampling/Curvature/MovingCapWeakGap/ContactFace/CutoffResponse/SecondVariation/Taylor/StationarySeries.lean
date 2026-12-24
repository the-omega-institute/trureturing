/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/StationarySeries
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Homogeneous residual corrections for a two-coordinate stationary equation. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.TruncatedTaylor

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
theorem implicit_error_isBigO_residual
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {l : Filter X}
    {G : A × B → B} {D : A × B →L[ℝ] B} {p : A × B}
    (hG : HasStrictFDerivAt G D p) (L : B ≃L[ℝ] B) (hL : ∀ z, D (0, z) = L z)
    {a : X → A} {b c : X → B}
    (hb : Tendsto (fun x => (a x, b x)) l (𝓝 p))
    (hc : Tendsto (fun x => (a x, c x)) l (𝓝 p)) :
    (fun x => b x - c x) =O[l] (fun x => G (a x, b x) - G (a x, c x)) := by
  let C := max 1 ‖(L.symm : B →L[ℝ] B)‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let e := 1 / (2 * C)
  have he : 0 < e := by dsimp [e]; positivity
  have hCe : C * e = 1 / 2 := by
    dsimp [e]
    field_simp
  have hRest := (hG.isLittleO.comp_tendsto (hb.prodMk_nhds hc)).def he
  refine isBigO_iff.2 ⟨2 * C, ?_⟩
  filter_upwards [hRest] with x hx
  let d := b x - c x
  let r := G (a x, b x) - G (a x, c x)
  change ‖r - D ((a x, b x) - (a x, c x))‖ ≤ e * ‖(a x, b x) - (a x, c x)‖ at hx
  rw [Prod.mk_sub_mk, sub_self, hL, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg d)] at hx
  have hInv : ‖d‖ ≤ C * ‖L d‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      ((L.symm : B →L[ℝ] B).le_opNorm (L d)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg (L d)))
  have hTri : ‖L d‖ ≤ ‖r‖ + ‖r - L d‖ := calc
    ‖L d‖ = ‖r - (r - L d)‖ := congrArg (fun z : B => ‖z‖) (by abel)
    _ ≤ ‖r‖ + ‖r - L d‖ := norm_sub_le _ _
  have hBound : ‖d‖ ≤ C * ‖r‖ + (1 / 2) * ‖d‖ := calc
    ‖d‖ ≤ C * ‖L d‖ := hInv
    _ ≤ C * (‖r‖ + ‖r - L d‖) := mul_le_mul_of_nonneg_left hTri hC.le
    _ ≤ C * (‖r‖ + e * ‖d‖) := by
      gcongr
    _ = C * ‖r‖ + (1 / 2) * ‖d‖ := by rw [mul_add, ← mul_assoc, hCe]
  change ‖d‖ ≤ 2 * C * ‖r‖
  linarith only [hBound]

theorem implicit_error_isLittleO_of_residual
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {l : Filter X}
    {G : A × B → B} {D : A × B →L[ℝ] B} {p : A × B}
    (hG : HasStrictFDerivAt G D p) (L : B ≃L[ℝ] B) (hL : ∀ z, D (0, z) = L z)
    {a : X → A} {b c : X → B} {q : X → ℝ}
    (hb : Tendsto (fun x => (a x, b x)) l (𝓝 p))
    (hc : Tendsto (fun x => (a x, c x)) l (𝓝 p))
    (hbZero : (fun x => G (a x, b x)) =ᶠ[l] 0)
    (hcApprox : (fun x => G (a x, c x)) =o[l] q) :
    (fun x => b x - c x) =o[l] q := by
  refine (implicit_error_isBigO_residual hG L hL hb hc).trans_isLittleO ?_
  refine hcApprox.neg_left.congr' ?_ .rfl
  filter_upwards [hbZero] with x hx
  change G (a x, b x) = 0 at hx
  rw [hx, zero_sub]

open Finsupp MvPowerSeries

private theorem truncTotal_eq_of_order_difference {σ : Type*} [Finite σ]
    {p q : MvPowerSeries σ ℝ} {n : ℕ} (h : n ≤ (p-q).order) :
    p.truncTotal n = q.truncTotal n := by
  ext m
  by_cases hm : m.degree < n
  · rw [coeff_truncTotal _ hm, coeff_truncTotal _ hm, ← sub_eq_zero, ← map_sub]
    exact coeff_of_lt_order ((Nat.cast_lt.mpr hm).trans_le h)
  · rw [coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt hm),
      coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt hm)]

private theorem order_difference_of_truncTotal_eq {σ : Type*} [Finite σ]
    {p q : MvPowerSeries σ ℝ} {n : ℕ} (h : p.truncTotal n = q.truncTotal n) :
    n ≤ (p - q).order := by
  refine nat_le_order fun m hm => ?_
  rw [map_sub, sub_eq_zero, ← coeff_truncTotal _ hm, ← coeff_truncTotal _ hm, h]

private theorem order_add_lower_bound {σ : Type*} {p q : MvPowerSeries σ ℝ}
    {n : ℕ∞} (hp : n ≤ p.order) (hq : n ≤ q.order) :
    n ≤ (p+q).order :=
  (le_min hp hq).trans min_order_le_add

private theorem eval_monomial_product_split {σ τ : Type*}
    (x : σ → MvPowerSeries τ ℝ) (i : σ) (m : σ →₀ ℕ) :
    (single i 1 + m).prod (fun j e => x j ^ e) = x i * m.prod (fun j e => x j ^ e) := by
  classical
  simp [Finsupp.prod_add_index', pow_add]

private theorem monomial_order_of_zero_constants {σ τ : Type*}
    {x : σ → MvPowerSeries τ ℝ} (hx : ∀ i, (x i).constantCoeff = 0) (m : σ →₀ ℕ) :
    m.degree ≤ (m.prod fun i e => x i ^ e).order := by
  classical
  change ((∑ i ∈ m.support, m i : ℕ) : ℕ∞) ≤ _
  rw [Nat.cast_sum, Finsupp.prod]
  exact (Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (hx i)).trans
    (le_order_prod _ _)

private theorem substituted_order_difference {σ τ : Type*} [Finite σ] [Finite τ]
    {a b : σ → MvPowerSeries τ ℝ} (ha : ∀ i, (a i).constantCoeff = 0)
    (hb : ∀ i, (b i).constantCoeff = 0) {k : ℕ}
    (hab : ∀ i, k ≤ (a i - b i).order) (p : MvPowerSeries σ ℝ) :
    k ≤ (p.subst a - p.subst b).order := by
  apply order_difference_of_truncTotal_eq
  rw [MvPowerSeries.truncTotal_subst ha, MvPowerSeries.truncTotal_subst hb]
  simp only [truncTotal_eq_of_order_difference (hab _)]

private theorem higher_monomial_difference_order {σ τ : Type*} [Finite σ] [Finite τ]
    {a b : σ → MvPowerSeries τ ℝ} (ha : ∀ i, (a i).constantCoeff = 0)
    (hb : ∀ i, (b i).constantCoeff = 0) {k : ℕ}
    (hab : ∀ i, k ≤ (a i - b i).order) (m : σ →₀ ℕ) (hm : 2 ≤ m.degree) :
    (k + 1 : ℕ) ≤ ((m.prod fun i e => a i ^ e) - (m.prod fun i e => b i ^ e)).order := by
  classical
  have hne : m.support.Nonempty := by
    by_contra! hn
    have hZero : m = 0 := by simpa using hn
    simp [hZero] at hm
  obtain ⟨i, hi⟩ := hne
  have hiLe : single i 1 ≤ m :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  let d := m - single i 1
  have hmSplit : single i 1 + d = m := by
    rw [add_comm, tsub_add_cancel_of_le hiLe]
  have hd : 1 ≤ d.degree := by
    rw [← hmSplit, map_add, Finsupp.degree_single] at hm
    omega
  let A := d.prod fun i e => a i ^ e
  let B := d.prod fun i e => b i ^ e
  have hA : 1 ≤ A.order := (show (1 : ℕ∞) ≤ d.degree from Nat.cast_le.mpr hd).trans
    (monomial_order_of_zero_constants ha d)
  have hb' : 1 ≤ (b i).order := (one_le_order_iff_constCoeff_eq_zero).2 (hb i)
  have hDiff : k ≤ (A-B).order := by
    simpa only [A, B, subst_monomial (hasSubst_of_constantCoeff_zero ha),
      subst_monomial (hasSubst_of_constantCoeff_zero hb), Algebra.smul_def, map_one, one_mul] using
      substituted_order_difference ha hb hab (MvPowerSeries.monomial d (1 : ℝ))
  rw [← hmSplit, eval_monomial_product_split, eval_monomial_product_split]
  change (k + 1 : ℕ) ≤ (a i * A - b i * B).order
  rw [show a i * A - b i * B = (a i - b i) * A + b i * (A-B) by ring]
  push_cast
  apply order_add_lower_bound
  · exact (add_le_add (hab i) hA).trans le_order_mul
  · rw [add_comm]
    exact (add_le_add hb' hDiff).trans le_order_mul

theorem higher_order_substitution_difference {σ τ : Type*} [Finite σ] [Finite τ]
    {a b : σ → MvPowerSeries τ ℝ} (ha : ∀ i, (a i).constantCoeff = 0)
    (hb : ∀ i, (b i).constantCoeff = 0) {k : ℕ}
    (hab : ∀ i, k ≤ (a i - b i).order) {p : MvPowerSeries σ ℝ} (hp : 2 ≤ p.order) :
    (k + 1 : ℕ) ≤ (p.subst a - p.subst b).order := by
  apply nat_le_order
  intro m hm
  rw [map_sub, sub_eq_zero, coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply finsum_congr
  intro d
  by_cases hd : d.degree < 2
  · simp [coeff_of_lt_order ((show (d.degree : ℕ∞) < 2 by exact_mod_cast hd).trans_le hp)]
  · have hp' := higher_monomial_difference_order ha hb hab d (Nat.le_of_not_gt hd)
    have hEq := coeff_of_lt_order ((Nat.cast_lt.mpr hm).trans_le hp')
    rw [map_sub, sub_eq_zero] at hEq
    rw [hEq]


private theorem degree_one_single {σ : Type*} (m : σ →₀ ℕ) (hm : m.degree = 1) :
    ∃ i, m = Finsupp.single i 1 := by
  classical
  have hne : m.support.Nonempty := by
    by_contra! hn
    have hZero : m = 0 := by simpa using hn
    simp [hZero] at hm
  obtain ⟨i, hi⟩ := hne
  have hiLe : single i 1 ≤ m :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  let d := m - single i 1
  have hs : single i 1 + d = m := by rw [add_comm, tsub_add_cancel_of_le hiLe]
  have hd : d.degree = 0 := by
    rw [← hs, map_add, Finsupp.degree_single] at hm
    omega
  exact ⟨i, by simpa [(Finsupp.degree_eq_zero_iff d).mp hd] using hs.symm⟩

private noncomputable def affinePart {σ : Type*} [Fintype σ] (p : MvPowerSeries σ ℝ) :=
  MvPowerSeries.C p.constantCoeff + ∑ i : σ, monomial (single i 1) (p.coeff (single i 1))

private theorem affine_remainder_order {σ : Type*} [Fintype σ] (p : MvPowerSeries σ ℝ) :
    2 ≤ (p - affinePart p).order := by
  classical
  apply MvPowerSeries.le_order
  intro m hm
  have hDegree : m.degree < 2 := by exact_mod_cast hm
  rcases (show m.degree = 0 ∨ m.degree = 1 by omega) with hZero | hOne
  · have h := (Finsupp.degree_eq_zero_iff m).mp hZero
    subst m
    rw [map_sub, sub_eq_zero, affinePart, map_add, map_sum, MvPowerSeries.coeff_C]
    have hne (i : σ) : 0 ≠ Finsupp.single i (1 : ℕ) :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPowerSeries.coeff_monomial, hne]
  · obtain ⟨i, rfl⟩ := degree_one_single m hOne
    have hSingle : ∀ j : σ, single i (1:ℕ) = single j 1 ↔ i = j :=
      fun j => Finsupp.single_left_injective one_ne_zero |>.eq_iff
    simp [affinePart, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_C, hSingle, eq_comm]

theorem linearized_substitution_difference {σ τ : Type*} [Fintype σ] [Finite τ]
    {a b : σ → MvPowerSeries τ ℝ} (ha : ∀ i, (a i).constantCoeff = 0)
    (hb : ∀ i, (b i).constantCoeff = 0) {k : ℕ}
    (hab : ∀ i, k ≤ (a i - b i).order) (p : MvPowerSeries σ ℝ) :
    (k + 1 : ℕ) ≤ ((p.subst a - p.subst b) -
      ∑ i : σ, p.coeff (single i 1) • (a i - b i)).order := by
  let A := substAlgHom (R := ℝ) (hasSubst_of_constantCoeff_zero ha)
  let B := substAlgHom (R := ℝ) (hasSubst_of_constantCoeff_zero hb)
  have hExpand (q : σ → MvPowerSeries τ ℝ) (hq : ∀ i, (q i).constantCoeff = 0) :
      (affinePart p).subst q = MvPowerSeries.C p.constantCoeff + ∑ i : σ, p.coeff (single i 1) • q i := by
    classical
    unfold affinePart
    have hq' := hasSubst_of_constantCoeff_zero hq
    simp only [← substAlgHom_apply hq', map_add, map_sum, substAlgHom_monomial]
    simp [substAlgHom_apply, Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  have hBound := higher_order_substitution_difference ha hb hab (affine_remainder_order p)
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero ha),
    ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hb), map_sub, map_sub] at hBound
  change (k + 1 : ℕ) ≤ (A p - A (affinePart p) - (B p - B (affinePart p))).order at hBound
  have hAffine : A (affinePart p) - B (affinePart p) =
      ∑ i : σ, p.coeff (single i 1) • (a i - b i) := by
    have hA := substAlgHom_apply (hasSubst_of_constantCoeff_zero ha) (affinePart p)
    have hB := substAlgHom_apply (hasSubst_of_constantCoeff_zero hb) (affinePart p)
    change A (affinePart p) = _ at hA
    change B (affinePart p) = _ at hB
    rw [hA, hB, hExpand a ha, hExpand b hb]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [show A p - A (affinePart p) - (B p - B (affinePart p)) =
      A p - B p - (A (affinePart p) - B (affinePart p)) by abel, hAffine] at hBound
  simpa only [A, B, substAlgHom_apply] using hBound


noncomputable def packStationarySeries (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) :
    Fin 4 → MvPowerSeries (Fin 2) ℝ := ![X 0, X 1, s 0, s 1]

private theorem packStationarySeries_constant {s : Fin 2 → MvPowerSeries (Fin 2) ℝ}
    (hs : ∀ i, (s i).constantCoeff = 0) (i : Fin 4) :
    (packStationarySeries s i).constantCoeff = 0 := by
  fin_cases i <;> simp [packStationarySeries, hs]

noncomputable def stationaryResidual (p : Fin 2 → MvPowerSeries (Fin 4) ℝ)
    (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) (i : Fin 2) :=
  (p i).subst (packStationarySeries s)

noncomputable def stationaryCorrection (p : Fin 2 → MvPowerSeries (Fin 4) ℝ)
    (c : Fin 2 → ℝ) (n : ℕ) (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) (i : Fin 2) :=
  s i - (c i)⁻¹ • (stationaryResidual p s i).homogeneousComponent n

private theorem homogeneous_component_order {σ : Type*} (p : MvPowerSeries σ ℝ) (n : ℕ) :
    n ≤ (p.homogeneousComponent n).order := by
  apply nat_le_order
  intro m hm
  simp [coeff_homogeneousComponent, Nat.ne_of_lt hm]

private theorem subtract_homogeneous_component_order {σ : Type*} {p : MvPowerSeries σ ℝ}
    {n : ℕ} (hp : n ≤ p.order) : (n + 1 : ℕ) ≤ (p - p.homogeneousComponent n).order := by
  apply nat_le_order
  intro m hm
  rw [map_sub, coeff_homogeneousComponent]
  by_cases h : m.degree = n
  · simp [h]
  · rw [ite_eq_right h, sub_zero]
    exact coeff_of_lt_order ((Nat.cast_lt.mpr (by omega : m.degree < n)).trans_le hp)

private theorem smul_homogeneous_component_order {σ : Type*} (p : MvPowerSeries σ ℝ) (c : ℝ) (n : ℕ) :
    n ≤ (c • p.homogeneousComponent n).order :=
  (homogeneous_component_order p n).trans le_order_smul

theorem stationaryCorrection_raises_order
    (p : Fin 2 → MvPowerSeries (Fin 4) ℝ) (c : Fin 2 → ℝ)
    (hc : ∀ i, c i ≠ 0)
    (hLower : ∀ i, (p i).coeff (single (2 : Fin 4) 1) = if i = 0 then c i else 0)
    (hUpper : ∀ i, (p i).coeff (single (3 : Fin 4) 1) = if i = 1 then c i else 0)
    (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) (hs : ∀ i, (s i).constantCoeff = 0)
    {n : ℕ} (hn : 0 < n) (hR : ∀ i, n ≤ (stationaryResidual p s i).order) :
    let next := stationaryCorrection p c n s
    (∀ i, (next i).constantCoeff = 0) ∧
      ∀ i, (n + 1 : ℕ) ≤ (stationaryResidual p next i).order := by
  intro next
  let H (i : Fin 2) := (stationaryResidual p s i).homogeneousComponent n
  have hNext (i : Fin 2) : next i - s i = -((c i)⁻¹ • H i) := by
    change s i - (c i)⁻¹ • H i - s i = _
    abel
  have hNextOrder (i : Fin 2) : n ≤ (next i - s i).order := by
    rw [hNext, order_neg]
    exact smul_homogeneous_component_order (stationaryResidual p s i) _ _
  have hs' (i : Fin 2) : (next i).constantCoeff = 0 := by
    have h := one_le_order_iff_constCoeff_eq_zero.mp
      ((show (1 : ℕ∞) ≤ n from Nat.cast_le.mpr hn).trans (hNextOrder i))
    simpa only [map_sub, hs i, sub_zero] using h
  have hInputDifference (j : Fin 4) : n ≤ (packStationarySeries next j - packStationarySeries s j).order := by
    fin_cases j <;> simp [packStationarySeries, hNextOrder, order_zero]
  refine ⟨hs', fun i => ?_⟩
  have hBound := linearized_substitution_difference (packStationarySeries_constant hs')
    (packStationarySeries_constant hs) hInputDifference (p i)
  have hLinear : (∑ j : Fin 4, (p i).coeff (single j 1) •
        (packStationarySeries next j - packStationarySeries s j)) = -(H i) := by
    fin_cases i <;>
      simp [Fin.sum_univ_succ, packStationarySeries, hLower, hUpper, hNext, smul_smul,
        hc]
  rw [hLinear, sub_neg_eq_add] at hBound
  have hOld := subtract_homogeneous_component_order (hR i)
  have hSum := order_add_lower_bound hBound hOld
  change (n + 1 : ℕ) ≤
    ((stationaryResidual p next i - stationaryResidual p s i + H i) +
      (stationaryResidual p s i - H i)).order at hSum
  rwa [show (stationaryResidual p next i - stationaryResidual p s i + H i) +
      (stationaryResidual p s i - H i) = stationaryResidual p next i by abel] at hSum

noncomputable def stationarySeries (p : Fin 2 → MvPowerSeries (Fin 4) ℝ) (c : Fin 2 → ℝ) :
    ℕ → Fin 2 → MvPowerSeries (Fin 2) ℝ
  | 0 => 0
  | n+1 => stationaryCorrection p c (n+1) (stationarySeries p c n)

theorem stationarySeries_residual_order
    (p : Fin 2 → MvPowerSeries (Fin 4) ℝ) (c : Fin 2 → ℝ)
    (h₀ : ∀ i, (p i).constantCoeff = 0) (hc : ∀ i, c i ≠ 0)
    (hLower : ∀ i, (p i).coeff (single (2 : Fin 4) 1) = if i = 0 then c i else 0)
    (hUpper : ∀ i, (p i).coeff (single (3 : Fin 4) 1) = if i = 1 then c i else 0)
    (n : ℕ) :
    (∀ i, (stationarySeries p c n i).constantCoeff = 0) ∧
      ∀ i, (n + 1 : ℕ) ≤ (stationaryResidual p (stationarySeries p c n) i).order := by
  induction n with
  | zero =>
    refine ⟨fun _ => map_zero _, fun i => ?_⟩
    change (1 : ℕ∞) ≤ (stationaryResidual p 0 i).order
    apply one_le_order_iff_constCoeff_eq_zero.2
    exact constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero (packStationarySeries_constant (s := 0) fun _ => map_zero _))
      (packStationarySeries_constant (s := 0) fun _ => map_zero _) (h₀ i)
  | succ n ih =>
    exact stationaryCorrection_raises_order p c hc hLower hUpper
      (stationarySeries p c n) ih.1 (Nat.succ_pos n) ih.2
