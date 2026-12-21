/- GID: D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries
   mirror-E: none(waiver:unbounded-symbolic-activity-series)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Funext, mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Nearest activity interval partitions of equal-total integer families give the same two-variable activity polynomial. -/

module

import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-!
# Activity intervals and directional-distance series

The internal direction is decreasing and the external direction is increasing,
as in Tóthmérész, *The two-variable hypergraph Tutte polynomial via embedding
activities*, Definition 3.5 and Theorem 3.3 (arXiv:2310.20639v2).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal

namespace D5.S3.Combinatorics.TothmereszActivitySeries

/-- The allowed displacements from the center of a coordinate interval. -/
def allowed (internal external : Bool) : Set ℤ :=
  {d | (d < 0 → internal = true) ∧ (0 < d → external = true)}

/-- The local contribution of a signed displacement. -/
noncomputable def weight (u v : ℝ≥0∞) (d : ℤ) : ℝ≥0∞ :=
  u ^ d.toNat * v ^ (-d).toNat

/-- The geometric tails on the allowed sides, with the center counted once. -/
noncomputable def coordinateFactor (u v : ℝ≥0∞) (internal external : Bool) : ℝ≥0∞ :=
  1 + (if external then u * (1 - u)⁻¹ else 0) +
    (if internal then v * (1 - v)⁻¹ else 0)

/-- The exact one-coordinate sum. The two tails exclude the center. -/
theorem tsum_coordinate (u v : ℝ≥0∞) (internal external : Bool) :
    (∑' d : allowed internal external, weight u v d) =
      coordinateFactor u v internal external := by
  classical
  let f := (allowed internal external).indicator (weight u v)
  change (∑' d : allowed internal external, weight u v d.val) = _
  rw [tsum_subtype]
  change (∑' d, f d) = _
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hzero : f (Int.ofNat 0) = 1 := by
    change f 0 = 1
    simp [f, allowed, weight]
  have hpos (n : ℕ) : f ((n + 1 : ℕ) : ℤ) = if external then u ^ (n + 1) else 0 := by
    have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
    have hmem : ((n + 1 : ℕ) : ℤ) ∈ allowed internal external ↔ external = true := by
      change ((_ < 0 → _) ∧ (0 < _ → _)) ↔ _
      simp only [hn, not_lt_of_ge hn.le, false_implies, true_and, true_implies]
    simp only [f, Set.indicator_apply, hmem, weight, Int.toNat_natCast,
      Int.toNat_neg_natCast, pow_zero, mul_one]
  have hneg (n : ℕ) : f (Int.negSucc n) = if internal then v ^ (n + 1) else 0 := by
    have hn : Int.negSucc n < 0 := by omega
    have hmem : Int.negSucc n ∈ allowed internal external ↔ internal = true := by
      change ((_ < 0 → _) ∧ (0 < _ → _)) ↔ _
      simp only [hn, not_lt_of_ge hn.le, false_implies, and_true, true_implies]
    have hd : (-Int.negSucc n).toNat = n + 1 := by omega
    simp only [f, Set.indicator_apply, hmem, weight, Int.toNat_negSucc, hd, pow_zero, one_mul]
  change (∑' n : ℕ, f (Int.ofNat n)) + (∑' n : ℕ, f (Int.negSucc n)) = _
  rw [tsum_eq_zero_add' ENNReal.summable, hzero]
  change (1 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) = _
  simp only [hpos, hneg, coordinateFactor]
  cases external <;> cases internal <;> simp [ENNReal.tsum_geometric_add_one]

universe w

/-- A product of local weights sums to the product of their unconditional sums. -/
theorem tsum_pi_product {ι : Type*} [Fintype ι] (β : ι → Type w)
    (f : ∀ i, β i → ℝ≥0∞) :
    (∑' x : ∀ i, β i, ∏ i, f i (x i)) = ∏ i, ∑' b : β i, f i b := by
  classical
  revert β f
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ (γ : α → Type w) (g : ∀ i, γ i → ℝ≥0∞),
      (∑' x : ∀ i, γ i, ∏ i, g i (x i)) = ∏ i, ∑' b : γ i, g i b)
    ?_ ?_ ?_ ι
  · intro α β _ e ih
    let : Fintype α := Fintype.ofEquiv β e.symm
    intro γ f
    let g : ∀ i : α, γ (e i) → ℝ≥0∞ := fun i => f (e i)
    calc
      (∑' x : ∀ i, γ i, ∏ i, f i (x i)) =
          ∑' x : ∀ i : α, γ (e i), ∏ i, g i (x i) := by
        rw [← (Equiv.piCongrLeft γ e).tsum_eq]
        congr 1
        funext x
        rw [← e.prod_comp]
        simp [g]
      _ = ∏ i : α, ∑' b : γ (e i), g i b := ih _ g
      _ = _ := e.prod_comp (fun i => ∑' b : γ i, f i b)
  · intro β f
    simp
  · intro α _ ih β f
    let e := Equiv.piOptionEquivProd (β := β)
    rw [← e.symm.tsum_eq]
    simp only [Fintype.prod_option]
    change (∑' x : β none × (∀ i : α, β (some i)),
      f none x.1 * ∏ i : α, f (some i) (x.2 i)) =
      (∑' b, f none b) * ∏ i : α, ∑' b, f (some i) b
    simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

/-- The increasing directional distance from a center to a lattice point. -/
def positiveDistance {ι : Type*} [Fintype ι] (h q : ι → ℤ) : ℕ :=
  ∑ i, (q i - h i).toNat

/-- The decreasing directional distance from a center to a lattice point. -/
def negativeDistance {ι : Type*} [Fintype ι] (h q : ι → ℤ) : ℕ :=
  ∑ i, (-(q i - h i)).toNat

/-- The Manhattan distance from a center to a lattice point. -/
def l1Distance {ι : Type*} [Fintype ι] (h q : ι → ℤ) : ℕ :=
  ∑ i, (q i - h i).natAbs

/-- Equal-total centers at the same Manhattan distance have the same directional distances. -/
theorem directionalDistances_eq {ι : Type*} [Fintype ι] {h k q : ι → ℤ}
    (htotal : ∑ i, h i = ∑ i, k i) (hdist : l1Distance h q = l1Distance k q) :
    positiveDistance h q = positiveDistance k q ∧
      negativeDistance h q = negativeDistance k q := by
  have hadd (c : ι → ℤ) : positiveDistance c q + negativeDistance c q = l1Distance c q := by
    simp only [positiveDistance, negativeDistance, l1Distance, ← Finset.sum_add_distrib,
      Int.toNat_add_toNat_neg_eq_natAbs]
  have hsub (c : ι → ℤ) :
      (positiveDistance c q : ℤ) - (negativeDistance c q : ℤ) = (∑ i, q i) - ∑ i, c i := by
    simp only [positiveDistance, negativeDistance, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_sub_toNat_neg _
  have hAdd := hadd h
  have kAdd := hadd k
  have hSub := hsub h
  have kSub := hsub k
  omega

/-- The coordinates active in each direction for every center in a finite family. -/
structure Activities {ι : Type*} (H : Finset (ι → ℤ)) where
  internal : H → ι → Bool
  external : H → ι → Bool

namespace Activities

variable {ι : Type*} {H : Finset (ι → ℤ)} (A : Activities H)

/-- The lattice point belongs to the activity interval of the center. -/
def Contains (h : H) (q : ι → ℤ) : Prop :=
  ∀ i, q i - h.val i ∈ allowed (A.internal h i) (A.external h i)

/-- Each lattice point belongs to one activity interval. -/
def Partitions : Prop := ∀ q, ∃! h, A.Contains h q

/-- Each interval uses a Manhattan-nearest center. -/
def IsNearest [Fintype ι] : Prop :=
  ∀ h q, A.Contains h q → ∀ k : H, l1Distance h.val q ≤ l1Distance k.val q

private abbrev Cell (h : H) := ∀ i, allowed (A.internal h i) (A.external h i)

private def point (p : Σ h, A.Cell h) : ι → ℤ :=
  fun i => p.1.val i + (p.2 i).val

private theorem contains_point (p : Σ h, A.Cell h) : A.Contains p.1 (A.point p) := by
  intro i
  simpa only [point, add_sub_cancel_left] using (p.2 i).property

private noncomputable def pointEquiv (cover : A.Partitions) :
    (Σ h, A.Cell h) ≃ (ι → ℤ) := by
  refine Equiv.ofBijective A.point ⟨?_, ?_⟩
  · rintro ⟨h, ds⟩ ⟨k, es⟩ heq
    have hk : A.Contains k (A.point ⟨h, ds⟩) := by
      rw [heq]
      exact A.contains_point ⟨k, es⟩
    have he : h = k := (cover _).unique (A.contains_point ⟨h, ds⟩) hk
    subst k
    congr 1
    funext i
    apply Subtype.ext
    exact add_left_cancel (congrFun heq i)
  · intro q
    obtain ⟨h, hh, _⟩ := cover q
    exact ⟨⟨h, fun i => ⟨q i - h.val i, hh i⟩⟩, funext fun i => by
      simp [point]⟩

/-- The product of coordinate factors, summed over the finite family. -/
noncomputable def factorSum [Fintype ι] (u v : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ h : H, ∏ i, coordinateFactor u v (A.internal h i) (A.external h i)

/-- A lattice sum with weights computed at the center of each point's activity interval. -/
theorem lattice_tsum [Fintype ι] (cover : A.Partitions) (center : (ι → ℤ) → H)
    (hc : ∀ q, A.Contains (center q) q) (u v : ℝ≥0∞) :
    (∑' q, u ^ positiveDistance (center q).val q * v ^ negativeDistance (center q).val q) =
      A.factorSum u v := by
  classical
  let f (q : ι → ℤ) :=
    u ^ positiveDistance (center q).val q * v ^ negativeDistance (center q).val q
  change (∑' q, f q) = _
  rw [← (A.pointEquiv cover).tsum_eq f, ENNReal.tsum_sigma']
  have hweight (h : H) (ds : A.Cell h) :
      f (A.point ⟨h, ds⟩) = ∏ i, weight u v (ds i) := by
    have he : center (A.point ⟨h, ds⟩) = h :=
      (cover _).unique (hc _) (A.contains_point ⟨h, ds⟩)
    simp only [f, he, positiveDistance, negativeDistance, point, add_sub_cancel_left, weight,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change (∑' (h : H) (ds : A.Cell h), f (A.point ⟨h, ds⟩)) = _
  rw [tsum_fintype]
  unfold factorSum
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [hweight]
  rw [tsum_pi_product (fun i => allowed (A.internal h i) (A.external h i))
    (fun _ d => weight u v d.val)]
  exact Finset.prod_congr rfl fun i _ => tsum_coordinate u v (A.internal h i) (A.external h i)

/-- The four coordinate factors are `1`, `X`, `Y`, and `X + Y - 1`. -/
noncomputable def polynomialFactor (internal external : Bool) : MvPolynomial Bool ℤ :=
  match internal, external with
  | false, false => 1
  | true, false => MvPolynomial.X false
  | false, true => MvPolynomial.X true
  | true, true => MvPolynomial.X false + MvPolynomial.X true - 1

/-- The integer activity polynomial, with internal variable `false` and external variable `true`. -/
noncomputable def polynomial [Fintype ι] : MvPolynomial Bool ℤ :=
  ∑ h : H, ∏ i, polynomialFactor (A.internal h i) (A.external h i)

private theorem tail_ne_top {r : ℝ≥0∞} (hr : r < 1) : r * (1 - r)⁻¹ ≠ ∞ :=
  ENNReal.mul_ne_top ((hr.trans ENNReal.one_lt_top).ne)
    (ENNReal.inv_ne_top.mpr (by simpa [tsub_eq_zero_iff_le] using not_le_of_gt hr))

private theorem coordinateFactor_ne_top {u v : ℝ≥0∞} (hu : u < 1) (hv : v < 1)
    (internal external : Bool) : coordinateFactor u v internal external ≠ ∞ := by
  cases internal <;> cases external <;>
    simp [coordinateFactor, tail_ne_top hu, tail_ne_top hv]

private theorem tail_toReal {r : ℝ≥0∞} (hr : r < 1) :
    (r * (1 - r)⁻¹).toReal = (1 - r.toReal)⁻¹ - 1 := by
  have hr' : r.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ((hr.trans ENNReal.one_lt_top).ne)
      ENNReal.one_ne_top).2 hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hr.le ENNReal.one_ne_top,
    ENNReal.toReal_one]
  calc
    r.toReal * (1 - r.toReal)⁻¹ = (1 - (1 - r.toReal)) * (1 - r.toReal)⁻¹ := by
      rw [sub_sub_cancel]
    _ = _ := by rw [sub_mul, one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr'.ne')]

private theorem eval_polynomial_eq_factorSum [Fintype ι] {u v : ℝ≥0∞} (hu : u < 1)
    (hv : v < 1) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun b : Bool =>
      if b then (1 - u.toReal)⁻¹ else (1 - v.toReal)⁻¹) A.polynomial =
      (A.factorSum u v).toReal := by
  classical
  unfold polynomial factorSum
  rw [ENNReal.toReal_sum (fun h _ => ENNReal.prod_ne_top fun i _ =>
    coordinateFactor_ne_top hu hv _ _)]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod, ENNReal.toReal_prod]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro i _
  cases A.internal h i <;> cases A.external h i <;>
    simp [polynomialFactor, coordinateFactor, MvPolynomial.eval₂_neg,
      ENNReal.toReal_add, tail_ne_top hu, tail_ne_top hv, tail_toReal hu, tail_toReal hv] <;> ring

private theorem parameter_for_real {x : ℝ} (hx : 1 < x) :
    ∃ r : ℝ≥0∞, r < 1 ∧ (1 - r.toReal)⁻¹ = x := by
  have hpos : 0 < x := zero_lt_one.trans hx
  have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  refine ⟨ENNReal.ofReal (1 - x⁻¹), ?_, ?_⟩
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact sub_lt_self _ (inv_pos.mpr hpos)
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hinv.le), sub_sub_cancel, inv_inv]

/-- Two nearest-center partitions of a finite constant-total family give the same activity
polynomial over the integers. -/
theorem polynomial_eq [Fintype ι] (B : Activities H)
    (htotal : ∀ h k : H, ∑ i, h.val i = ∑ i, k.val i)
    (coverA : A.Partitions) (coverB : B.Partitions)
    (nearA : A.IsNearest) (nearB : B.IsNearest) :
    A.polynomial = B.polynomial := by
  classical
  let centerA (q : ι → ℤ) := (coverA q).exists.choose
  let centerB (q : ι → ℤ) := (coverB q).exists.choose
  have hA (q : ι → ℤ) : A.Contains (centerA q) q := (coverA q).exists.choose_spec
  have hB (q : ι → ℤ) : B.Contains (centerB q) q := (coverB q).exists.choose_spec
  have hseries (u v : ℝ≥0∞) : A.factorSum u v = B.factorSum u v := by
    rw [← A.lattice_tsum coverA centerA hA, ← B.lattice_tsum coverB centerB hB]
    congr 1
    funext q
    obtain ⟨hp, hn⟩ := directionalDistances_eq (htotal (centerA q) (centerB q))
      (le_antisymm (nearA _ _ (hA q) (centerB q)) (nearB _ _ (hB q) (centerA q)))
    rw [hp, hn]
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  apply MvPolynomial.funext_set (fun _ : Bool => Set.Ioi (1 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  obtain ⟨u, hu, heu⟩ := parameter_for_real (hx true (Set.mem_univ _))
  obtain ⟨v, hv, hev⟩ := parameter_for_real (hx false (Set.mem_univ _))
  have he : (fun b : Bool => if b then (1 - u.toReal)⁻¹ else (1 - v.toReal)⁻¹) = x := by
    funext b
    cases b <;> assumption
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← he, A.eval_polynomial_eq_factorSum hu hv,
    B.eval_polynomial_eq_factorSum hu hv, hseries]

end Activities

end D5.S3.Combinatorics.TothmereszActivitySeries
