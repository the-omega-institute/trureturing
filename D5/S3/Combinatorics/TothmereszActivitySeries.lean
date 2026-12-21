module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators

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
  ·
    intro β f
    simp
  · intro α _ ih
    intro β f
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

end D5.S3.Combinatorics.TothmereszActivitySeries
