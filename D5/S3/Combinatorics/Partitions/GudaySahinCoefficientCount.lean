/- GID: D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/GudaySahinCoefficientCount
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.claim; result=D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.result; claim=D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.claim
   digest: The residue exclusions admit 25 distinct coefficient products at cutoff 6 and sum 9. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # A counterexample to Güday–Sahin's coefficient count -/

namespace D5.S3.Combinatorics.Partitions.GudaySahinCoefficientCount

/-- Ordered triples of parts in `[0,m]` summing to `d`. -/
def partitions (m d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let parts := Finset.range (m + 1)
  (parts ×ˢ (parts ×ˢ parts)).filter fun (x, y, z) => x + y + z = d

/-- Triples with pairwise distinct integer parts. -/
def distinctPartitions (m d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (partitions m d).filter fun (x, y, z) => x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- The two residue exclusions in equation (13). -/
def admissiblePartitions (m d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (partitions m d).filter fun (x, y, z) =>
    y % 3 ≠ (x + 1) % 3 ∧ z % 3 ≠ (x + 2) % 3

/-- The numerical product set from Conjecture 2. -/
noncomputable def products (m d : ℕ) (a : Fin 3 → ℕ → ℝ) : Finset ℝ := by
  classical
  exact (admissiblePartitions m d).image fun (x, y, z) => a 0 x * a 1 y * a 2 z

/-- Güday–Sahin, INTEGERS 26 (2026), A5, Conjecture 2. -/
def claim : Prop :=
  ∀ (m : ℕ), 3 < m →
    ∀ (a : Fin 3 → ℕ → ℝ), (∀ i, a i 0 = 1) → (∀ i, a i m ≠ 0) →
      ∀ (d : ℕ), d ≤ 3 * m → 3 ∣ d →
        ((products m d a).card : ℝ) =
          ((partitions m d).card : ℝ) - ((distinctPartitions m d).card : ℝ) / 2

private def integerProducts : Finset ℕ :=
  (admissiblePartitions 6 9).image fun (x, y, z) => 2 ^ x * 3 ^ y * 5 ^ z

private def coefficients (i : Fin 3) (j : ℕ) : ℝ :=
  ((if i = 0 then 2 else if i = 1 then 3 else 5 : ℕ) ^ j : ℕ)

/-- At `m = 6` and `d = 9` the numerical product set has 25 elements.
The conjectured expression is `37 - 30 / 2 = 22`. -/
theorem result : ¬ claim := by
  intro conjecture
  have equation := conjecture 6 (by decide) coefficients
    (fun i => by simp [coefficients])
    (fun i => by by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;> simp [coefficients, h₀, h₁]) 9 (by decide) (by decide)
  have productCount : (products 6 9 coefficients).card = integerProducts.card := by
    classical
    rw [show products 6 9 coefficients = integerProducts.image ((↑) : ℕ → ℝ) by
      unfold products integerProducts
      rw [Finset.image_image]
      congr 1
      funext t
      rcases t with ⟨x, y, z⟩
      simp [coefficients, Nat.cast_mul]]
    exact Finset.card_image_of_injective _ Nat.cast_injective
  have allCount : (partitions 6 9).card = 37 := by decide
  have distinctCount : (distinctPartitions 6 9).card = 30 := by decide
  have integerCount : integerProducts.card = 25 := by decide
  rw [productCount, allCount, distinctCount, integerCount] at equation
  norm_num at equation

end D5.S3.Combinatorics.Partitions.GudaySahinCoefficientCount
