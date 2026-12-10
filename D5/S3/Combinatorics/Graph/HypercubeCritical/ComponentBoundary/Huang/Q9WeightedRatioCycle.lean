/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle
   generality: G
   mirror-B: none(waiver:finite-weighted-cycle-identity)
   mirror-E: none(waiver:finite-weighted-cycle-identity)
   anchors: []
   utility: none
   digest: Vacant Huang row cycles force coordinate multiplicity balance under universal weights. -/
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-! Weighted product identities for cycles of two-contact vacant Huang rows. -/

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9WeightedRatioCycle

open scoped BigOperators
open BalancedCriticalSpectrum (Q flip)
open Q9IsotropicHuang (weightedAction flipSign)

variable {X I : Type*} [Fintype X]

/-- Multiplying the amplitude equations cancels all amplitudes because the
successor permutes the cycle indices. -/
theorem permuted_ratio_product (next : Equiv.Perm X) (a u v : X → ℝ)
    (ha : ∀ x, a x ≠ 0) (hrow : ∀ x, u x * a x = v x * a (next x)) :
    (∏ x, u x) = ∏ x, v x := by
  classical
  have hprod : (∏ x, u x * a x) = ∏ x, v x * a (next x) :=
    Finset.prod_congr rfl (fun x _ => hrow x)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp next a] at hprod
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun x _ => ha x)) hprod

/-- If the coordinate products agree for every strictly positive weight,
then the two lists of coordinate labels have the same multiplicities. -/
theorem universal_product_coordinate_count [DecidableEq I] (left right : X → I)
    (h : ∀ w : I → ℝ, (∀ i, 0 < w i) →
      (∏ x, w (left x)) = ∏ x, w (right x)) (i : I) :
    (Finset.univ.filter (fun x => left x = i)).card =
      (Finset.univ.filter (fun x => right x = i)).card := by
  classical
  let w : I → ℝ := fun j => if j = i then 2 else 1
  have hw (j : I) : 0 < w j := by
    by_cases hj : j = i <;> simp [w, hj]
  have count_product (f : X → I) :
      (∏ x, w (f x)) = (2 : ℝ) ^ (Finset.univ.filter fun x => f x = i).card := by
    change (∏ x, if f x = i then (2 : ℝ) else 1) = _
    rw [← Finset.prod_filter]
    simp
  have hh := h w hw
  rw [count_product left, count_product right] at hh
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) hh

private theorem flipSign_abs {n : ℕ} (i : Fin n) (x : Q n) :
    |(flipSign i x : ℝ)| = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => norm_num [flipSign]
    | succ i =>
      change |(((if x 0 then 1 else -1) * flipSign i (Sensitivity.π x) : ℤ) : ℝ)| = 1
      rw [Int.cast_mul, abs_mul, ih]
      cases x 0 <;> norm_num

/-- A vacant Huang row with just two potentially nonzero contacts forces
equality of their weighted absolute amplitudes. -/
theorem two_contact_ratio (w : Fin 9 → ℝ) (f : Q 9 → ℝ) (y : Q 9)
    (i j : Fin 9) (hij : i ≠ j) (hw : ∀ k, 0 < w k)
    (hzero : weightedAction w f y = 0)
    (hrest : ∀ k, k ≠ i → k ≠ j → f (flip y k) = 0) :
    w i * |f (flip y i)| = w j * |f (flip y j)| := by
  classical
  let term (k : Fin 9) := w k * (flipSign k y : ℝ) * f (flip y k)
  have hsum : (∑ k, term k) = term i + term j := by
    calc
      (∑ k, term k) = ∑ k ∈ ({i,j} : Finset (Fin 9)), term k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hki : k ≠ i := by intro h; subst k; simp at hk
        have hkj : k ≠ j := by intro h; subst k; simp at hk
        simp [term, hrest k hki hkj]
      _ = term i + term j := by simp [hij]
  have heq : term i + term j = 0 := by
    rw [← hsum]
    exact hzero
  have hneg : term i = -term j := eq_neg_of_add_eq_zero_left heq
  have habs := congrArg abs hneg
  rw [abs_neg] at habs
  simpa [term, abs_mul, abs_of_pos (hw _), flipSign_abs] using habs

/-- A permutation of occupied vertices connected by two-contact vacant rows
forces equality of the products of the two direction-weight words. -/
theorem weighted_absent_cycle_product (next : Equiv.Perm X)
    (u gap : X → Q 9) (left right : X → Fin 9) (w : Fin 9 → ℝ)
    (f : Q 9 → ℝ) (hw : ∀ i, 0 < w i) (hn : ∀ x, f (u x) ≠ 0)
    (hd : ∀ x, left x ≠ right x)
    (hl : ∀ x, flip (gap x) (left x) = u x)
    (hr : ∀ x, flip (gap x) (right x) = u (next x))
    (hz : ∀ x, weightedAction w f (gap x) = 0)
    (ho : ∀ x k, k ≠ left x → k ≠ right x → f (flip (gap x) k) = 0) :
    (∏ x, w (left x)) = ∏ x, w (right x) := by
  apply permuted_ratio_product next (fun x => |f (u x)|)
  · intro x
    exact abs_ne_zero.mpr (hn x)
  · intro x
    have h := two_contact_ratio w f (gap x) (left x) (right x) (hd x) hw (hz x) (ho x)
    simpa only [hl x, hr x] using h

/-- Universal positive-weight feasibility forces each coordinate to occur
equally often on the two sides of the vacant-row cycle. -/
theorem universal_absent_cycle_coordinate_count (next : Equiv.Perm X)
    (u gap : X → Q 9) (left right : X → Fin 9)
    (hd : ∀ x, left x ≠ right x)
    (hl : ∀ x, flip (gap x) (left x) = u x)
    (hr : ∀ x, flip (gap x) (right x) = u (next x))
    (h : ∀ w : Fin 9 → ℝ, (∀ i, 0 < w i) → ∃ f : Q 9 → ℝ,
      (∀ x, f (u x) ≠ 0) ∧ (∀ x, weightedAction w f (gap x) = 0) ∧
      (∀ x k, k ≠ left x → k ≠ right x → f (flip (gap x) k) = 0))
    (i : Fin 9) :
    (Finset.univ.filter (fun x => left x = i)).card =
      (Finset.univ.filter (fun x => right x = i)).card := by
  apply universal_product_coordinate_count left right _ i
  intro w hw
  obtain ⟨f, hn, hz, ho⟩ := h w hw
  exact weighted_absent_cycle_product next u gap left right w f hw hn hd hl hr hz ho

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9WeightedRatioCycle
