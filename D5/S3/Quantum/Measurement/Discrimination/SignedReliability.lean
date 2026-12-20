/- GID: D5/S3/Quantum/Measurement/Discrimination/SignedReliability
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/SignedReliability
   mirror-E: none(waiver:finite-binary-signed-reliability-budget)
   anchors: []
   utility: none
   digest: Feasible coarse reliability budgets are equivalent to one signed stochastic channel for both input laws. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Measurement.Discrimination.SignedReliability
variable {I J R : Type*} [Fintype I] [Fintype J] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Same-sign and flipped-sign masses in an equivariant coupling of two
    finite symmetric binary experiments. -/
structure SignedCoupling (mu x : I → R) (nu y : J → R) where
  same : I → J → R
  flip : I → J → R
  same_nonneg : ∀ i j, 0 ≤ same i j
  flip_nonneg : ∀ i j, 0 ≤ flip i j
  rows : ∀ i, (∑ j, (same i j + flip i j)) = mu i
  cols : ∀ j, (∑ i, (same i j + flip i j)) = nu j
  bias : ∀ j, (∑ i, (same i j - flip i j) * x i) = nu j * y j

def Budget (mu x : I → R) (nu y : J → R) : Prop :=
  ∃ g : I → J → R, (∀ i j, 0 ≤ g i j) ∧
    (∀ i, (∑ j, g i j) = mu i) ∧
    (∀ j, (∑ i, g i j) = nu j) ∧
    (∀ j, nu j * y j ≤ ∑ i, g i j * x i)

theorem budget_iff_signed (mu x : I → R) (nu y : J → R)
    (hx : ∀ i, 0 ≤ x i) (hν : ∀ j, 0 ≤ nu j) (hy : ∀ j, 0 ≤ y j) :
    Budget mu x nu y ↔ Nonempty (SignedCoupling mu x nu y) := by
  constructor
  · rintro ⟨g,hg,hr,hc,hb⟩
    let B (j : J) := ∑ i, g i j * x i
    let q (j : J) := if B j = 0 then 0 else nu j * y j / B j
    have hb0 (j : J) : 0 ≤ B j := Finset.sum_nonneg (fun i _ => mul_nonneg (hg i j) (hx i))
    have hd0 (j : J) : 0 ≤ nu j * y j := mul_nonneg (hν j) (hy j)
    have hq0 (j : J) : 0 ≤ q j := by
      unfold q
      split
      · exact le_refl _
      · exact div_nonneg (hd0 j) (hb0 j)
    have hq1 (j : J) : q j ≤ 1 := by
      unfold q
      split
      · norm_num
      · exact (div_le_iff₀ (lt_of_le_of_ne (hb0 j) (Ne.symm ‹B j ≠ 0›))).2 (by simpa using hb j)
    have hqB (j : J) : q j * B j = nu j * y j := by
      unfold q
      split
      · have hh := hb j
        change nu j * y j ≤ B j at hh
        linarith [hd0 j, ‹B j = 0›]
      · exact div_mul_cancel₀ _ ‹B j ≠ 0›
    let a (i : I) (j : J) := g i j * (1 + q j) / 2
    let b (i : I) (j : J) := g i j * (1 - q j) / 2
    have hab (i : I) (j : J) : a i j + b i j = g i j := by dsimp [a,b]; ring
    have hab' (i : I) (j : J) : (a i j - b i j)*x i = q j * (g i j * x i) := by
      dsimp [a,b]; ring
    refine ⟨⟨a,b,?_,?_,?_,?_,?_⟩⟩
    · intro i j
      exact div_nonneg (mul_nonneg (hg i j) (by linarith [hq0 j])) (by norm_num)
    · intro i j
      exact div_nonneg (mul_nonneg (hg i j) (by linarith [hq1 j])) (by norm_num)
    · intro i
      simpa only [hab] using hr i
    · intro j
      simpa only [hab] using hc j
    · intro j
      simp_rw [hab']
      rw [← Finset.mul_sum]
      exact hqB j
  · rintro ⟨S⟩
    refine ⟨fun i j => S.same i j + S.flip i j,
      fun i j => add_nonneg (S.same_nonneg i j) (S.flip_nonneg i j),S.rows,S.cols,?_⟩
    intro j
    rw [← S.bias]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [S.flip_nonneg i j]) (hx i)

/-- A single common two-sign stochastic kernel. Both target signs are represented
    using the two conditional transition probabilities c (same) and d (flip). -/
theorem budget_to_common_channel (mu x : I → R) (nu y : J → R)
    (hmu : ∀ i, 0 < mu i) (hx : ∀ i, 0 ≤ x i) (hν : ∀ j, 0 ≤ nu j)
    (hy : ∀ j, 0 ≤ y j) (H : Budget mu x nu y) :
    ∃ c d : I → J → R, (∀ i j, 0 ≤ c i j ∧ 0 ≤ d i j) ∧
      (∀ i, (∑ j, (c i j + d i j)) = 1) ∧
      ∀ s : R, ∀ j, (∑ i, (mu i*(1+s*x i)/2*c i j + mu i*(1-s*x i)/2*d i j))
        = nu j*(1+s*y j)/2 := by
  obtain ⟨S⟩ := (budget_iff_signed mu x nu y hx hν hy).1 H
  refine ⟨fun i j => S.same i j / mu i, fun i j => S.flip i j / mu i, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨div_nonneg (S.same_nonneg i j) (hmu i).le,div_nonneg (S.flip_nonneg i j) (hmu i).le⟩
  · intro i
    simp_rw [← add_div]
    rw [← Finset.sum_div,S.rows,div_self (hmu i).ne']
  · intro s j
    have h (i : I) : mu i*(1+s*x i)/2*(S.same i j/mu i) +
      mu i*(1-s*x i)/2*(S.flip i j/mu i) =
      ((S.same i j + S.flip i j) + s*((S.same i j-S.flip i j)*x i))/2 := by
      field_simp [(hmu i).ne']
      ring
    simp_rw [h]
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,S.cols,S.bias]
    ring
/-- Necessity of the entire hinge profile, directly from the finite budget. -/
theorem stop_loss_of_budget (mu x : I → R) (nu y : J → R) (H : Budget mu x nu y)
    (hν : ∀ j, 0 ≤ nu j) (t : R) :
    (∑ j, nu j * max (y j - t) 0) ≤ ∑ i, mu i * max (x i - t) 0 := by
  obtain ⟨g,hg,hr,hc,hb⟩ := H
  have hcol (j : J) : nu j * max (y j - t) 0 ≤ ∑ i, g i j * max (x i - t) 0 := by
    rw [mul_max_of_nonneg _ _ (hν j),mul_zero]
    refine max_le ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hg i j) (le_max_right _ _))
    calc
      nu j * (y j - t) ≤ ∑ i, g i j * (x i - t) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,hc]
        linarith [hb j]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hg i j)
  calc
    _ ≤ ∑ j, ∑ i, g i j * max (x i - t) 0 := Finset.sum_le_sum fun j _ => hcol j
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hr]

/-- Budget feasibility is exactly the feasibility of one flip-equivariant
    stochastic kernel simultaneously transporting the signed input laws. -/
theorem budget_iff_common_channel (mu x : I → R) (nu y : J → R)
    (hmu : ∀ i, 0 < mu i) (hx : ∀ i, 0 ≤ x i) (hν : ∀ j, 0 ≤ nu j)
    (hy : ∀ j, 0 ≤ y j) :
    Budget mu x nu y ↔
      ∃ c d : I → J → R, (∀ i j, 0 ≤ c i j ∧ 0 ≤ d i j) ∧
      (∀ i, (∑ j, (c i j + d i j)) = 1) ∧
      ∀ s : R, ∀ j, (∑ i, (mu i*(1+s*x i)/2*c i j + mu i*(1-s*x i)/2*d i j))
        = nu j*(1+s*y j)/2 := by
  refine ⟨budget_to_common_channel mu x nu y hmu hx hν hy,?_⟩
  rintro ⟨c,d,hcd,hrow,hact⟩
  apply (budget_iff_signed mu x nu y hx hν hy).2
  refine ⟨⟨fun i j => mu i*c i j,fun i j => mu i*d i j,
    fun i j => mul_nonneg (hmu i).le (hcd i j).1,
    fun i j => mul_nonneg (hmu i).le (hcd i j).2,?_,?_,?_⟩⟩
  · intro i
    simp_rw [← mul_add]
    rw [← Finset.mul_sum,hrow,mul_one]
  · intro j
    have h (i : I) : mu i * (1+0*x i)/2*c i j + mu i*(1-0*x i)/2*d i j =
        (mu i*c i j+mu i*d i j)/2 := by ring
    have H := hact 0 j
    simp_rw [h] at H
    rw [← Finset.sum_div] at H
    linarith
  · intro j
    have h (s : R) (i : I) :
        mu i*(1+s*x i)/2*c i j + mu i*(1-s*x i)/2*d i j =
          ((mu i*c i j+mu i*d i j)+s*((mu i*c i j-mu i*d i j)*x i))/2 := by ring
    have Hp := hact 1 j
    have Hm := hact (-1) j
    simp_rw [h] at Hp Hm
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at Hp Hm
    linarith

end D5.S3.Quantum.Measurement.Discrimination.SignedReliability
