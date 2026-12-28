/- GID: D5/S3/Combinatorics/Probability/SignedParityMarginal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/SignedParityMarginal
   mirror-E: none(waiver:finite-signed-marginal-theorem)
   anchors: []
   utility: none
   digest: Sharp signed negative mass for finite odd-parity marginals inside the forbidden simplex, with explicit singleton and farthest-parity certificates. -/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.SignedParityMarginal
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I] [DecidableEq I]

def negMass (μ : Finset I → ℝ) : ℝ :=
  ∑ S : Finset I, max (-μ S) 0

def edgeMass (μ : Finset I → ℝ) (i : I) : ℝ :=
  ∑ S : Finset I, if i ∈ S then μ S else 0

def OddLaw (μ : Finset I → ℝ) (z : I → ℝ) : Prop :=
  (∑ S : Finset I, μ S) = 1 ∧
  (∀ S : Finset I, ¬ Odd S.card → μ S = 0) ∧
  (∀ i : I, edgeMass μ i = z i)

theorem sum_edgeMass (μ : Finset I → ℝ) :
    (∑ i : I, edgeMass μ i) = ∑ S : Finset I, μ S * (S.card : ℝ) := by
  unfold edgeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- A signed law supported on odd patterns can lower total expected Hamming
weight only by paying negative mass times the maximum weight difference. -/
theorem odd_law_distance_lower (μ : Finset I → ℝ) (z : I → ℝ) (D : ℕ)
    (h : OddLaw μ z) (hD : ∀ S : Finset I, Odd S.card → S.card ≤ D) :
    1 - (∑ i : I, z i) ≤ ((D : ℝ) - 1) * negMass μ := by
  have point (S : Finset I) :
      μ S - ((D : ℝ) - 1) * max (-μ S) 0 ≤ μ S * (S.card : ℝ) := by
    by_cases ho : Odd S.card
    · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (show 1 ≤ S.card from by obtain ⟨k,hk⟩ := ho; omega)
      have hd : (S.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD S ho
      by_cases hp : 0 ≤ μ S
      · rw [max_eq_right (by linarith : -μ S ≤ 0)]
        have hh := mul_le_mul_of_nonneg_left h1 hp
        simpa using hh
      · rw [max_eq_left (by linarith : 0 ≤ -μ S)]
        have hh := mul_le_mul_of_nonpos_left hd (le_of_lt (lt_of_not_ge hp))
        nlinarith
    · rw [h.2.1 S ho]
      simp
  have hs := Finset.sum_le_sum (fun S (_ : S ∈ (Finset.univ : Finset (Finset I))) => point S)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.1, ← sum_edgeMass] at hs
  simp_rw [h.2.2] at hs
  unfold negMass
  linarith

def nearMass (z : I → ℝ) (q : Finset I) (t : ℝ) (S : Finset I) : ℝ :=
  ∑ i : I, if S = {i} then z i + (if i ∈ q then t else 0) else 0

def repair (z : I → ℝ) (q : Finset I) (t : ℝ) (S : Finset I) : ℝ :=
  nearMass z q t S - if S = q then t else 0

private theorem nearMass_nonneg (z : I → ℝ) (q : Finset I) (t : ℝ)
    (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) (S : Finset I) :
    0 ≤ nearMass z q t S := by
  unfold nearMass
  apply Finset.sum_nonneg
  intro i _
  by_cases h : S = {i}
  · simp only [h, ite_true]
    by_cases hq : i ∈ q <;> simp [hq, hz i, add_nonneg (hz i) ht]
  · simp [h]

private theorem nearMass_q_zero (z : I → ℝ) (q : Finset I) (t : ℝ)
    (hq : 3 ≤ q.card) : nearMass z q t q = 0 := by
  unfold nearMass
  apply Finset.sum_eq_zero
  intro i _
  have hn : q ≠ {i} := by
    intro h; rw [h, Finset.card_singleton] at hq; omega
  simp [hn]

theorem repair_negMass (z : I → ℝ) (q : Finset I) (t : ℝ)
    (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) (hq : 3 ≤ q.card) :
    negMass (repair z q t) = t := by
  unfold negMass
  calc
    _ = ∑ S : Finset I, if S = q then t else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : S = q
      · subst S
        simp [repair, nearMass_q_zero z q t hq, max_eq_left ht]
      · simp [repair, h, max_eq_right (neg_nonpos.mpr (nearMass_nonneg z q t hz ht S))]
    _ = t := by simp

theorem repair_total (z : I → ℝ) (q : Finset I) (t : ℝ) :
    (∑ S : Finset I, repair z q t S) =
      (∑ i : I, z i) + ((q.card : ℝ) - 1) * t := by
  unfold repair nearMass
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp
  ring

theorem repair_marginal (z : I → ℝ) (q : Finset I) (t : ℝ) (i : I) :
    edgeMass (repair z q t) i = z i := by
  unfold edgeMass repair nearMass
  have hd : (∑ S : Finset I, if i ∈ S then
      ((∑ j : I, if S = {j} then z j + (if j ∈ q then t else 0) else 0) -
        (if S = q then t else 0)) else 0) =
      (∑ S : Finset I, if i ∈ S then
        ∑ j : I, if S = {j} then z j + (if j ∈ q then t else 0) else 0 else 0) -
      ∑ S : Finset I, if i ∈ S then (if S = q then t else 0) else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    split <;> simp_all
  rw [hd]
  have hswap : (∑ S : Finset I, if i ∈ S then
        ∑ j : I, if S = {j} then z j + (if j ∈ q then t else 0) else 0 else 0) =
      ∑ j : I, ∑ S : Finset I, if S = {j} then
        (if i ∈ S then z j + (if j ∈ q then t else 0) else 0) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : i ∈ S <;> simp [h]
  rw [hswap]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mem_singleton]
  have hneg : (∑ S : Finset I, if i ∈ S then (if S = q then t else 0) else 0) =
      if i ∈ q then t else 0 := by
    rw [show (∑ S : Finset I, if i ∈ S then (if S = q then t else 0) else 0) =
        ∑ S : Finset I, if S = q then (if i ∈ S then t else 0) else 0 by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : S = q <;> simp [h]]
    simp
  rw [hneg]
  simp

theorem repair_odd_support (z : I → ℝ) (q : Finset I) (t : ℝ) (hq : Odd q.card) :
    ∀ S : Finset I, ¬ Odd S.card → repair z q t S = 0 := by
  intro S hS
  have hnq : S ≠ q := fun he => hS (he ▸ hq)
  unfold repair nearMass
  simp only [hnq, ite_false, sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  have hni : S ≠ {i} := by
    intro e
    apply hS
    simp [e]
  simp [hni]

/-- Exact minimum negative mass for an odd-supported law when the requested
marginals lie in the forbidden simplex. The positive part uses singleton
patterns and the negative part is a maximal-cardinality odd pattern. -/
theorem exact_negative_mass (z : I → ℝ) (q : Finset I)
    (hz : ∀ i, 0 ≤ z i) (hs : (∑ i : I, z i) ≤ 1)
    (hqodd : Odd q.card) (hq3 : 3 ≤ q.card)
    (hqmax : ∀ S : Finset I, Odd S.card → S.card ≤ q.card) :
    let t := (1 - (∑ i : I, z i)) / ((q.card : ℝ) - 1)
    (∃ μ, OddLaw μ z ∧ negMass μ = t) ∧
     (∀ μ, OddLaw μ z → t ≤ negMass μ) := by
  dsimp only
  let t := (1 - (∑ i : I, z i)) / ((q.card : ℝ) - 1)
  have hd : 0 < (q.card : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q.card : ℝ) := by exact_mod_cast hq3
    linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs) hd.le
  refine ⟨⟨repair z q t, ⟨?_, repair_odd_support z q t hqodd, repair_marginal z q t⟩,
    repair_negMass z q t hz ht hq3⟩, ?_⟩
  · rw [repair_total]
    dsimp [t]
    field_simp
    ring
  · intro μ h
    apply (div_le_iff₀ hd).2
    rw [mul_comm]
    exact odd_law_distance_lower μ z q.card h hqmax
end
end D5.S3.Combinatorics.Probability.SignedParityMarginal
