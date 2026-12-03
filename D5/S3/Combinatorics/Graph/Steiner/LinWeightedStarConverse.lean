/- GID: D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a strictly increasing arithmetic-progression palette the full weighted-star span law identifies probability mixtures exactly up to the sharp palette bound. -/

import D5.S3.Combinatorics.Graph.Steiner.LinWeightedStarSpans
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Nonidentifiability on arithmetic-progression palettes

The two mixing masses are the pushforwards of uniform permutations of
opposite parities. The leaf at `i` has palette index `i + π i`. Swapping
the images at the first two selected leaves preserves their sum and reverses
parity. The profile of the identity permutation has a unique preimage.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace LinWeightedStar

private theorem kernel_comp_perm {r m : ℕ} (palette : Fin m → ℝ)
    (c : Fin (r + 2) → Fin m) (τ : Equiv.Perm (Fin (r + 2))) (z : Reading r) :
    kernel palette (c ∘ τ) z = kernel palette c z := by
  classical
  unfold kernel uniformMass
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

private theorem kernel_sortProfile {r m : ℕ} (palette : Fin m → ℝ)
    (c : Fin (r + 2) → Fin m) (z : Reading r) :
    kernel palette (sortProfile c).1 z = kernel palette c z :=
  kernel_comp_perm palette c (Tuple.sort c) z

private theorem sum_uniformMass_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (g : β → ℝ) :
    ∑ y, uniformMass f y * g y = (∑ x, g (f x)) / Fintype.card α := by
  classical
  simp only [uniformMass, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, one_mul, zero_mul]
  simp

private theorem uniformMass_nonneg {α β : Type*} [Fintype α] (f : α → β) (z : β) :
    0 ≤ uniformMass f z := by
  unfold uniformMass
  exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (by positivity)

private theorem sum_uniformMass {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β) : ∑ y, uniformMass f y = 1 := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simpa [hcard] using sum_uniformMass_mul f (fun _ => 1)

private def affineIndices {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    (π : Equiv.Perm (Fin (r + 2))) (i : Fin (r + 2)) : Fin m :=
  ⟨i.val + (π i).val, by have := i.isLt; have := (π i).isLt; omega⟩

private theorem sum_sorted {n m : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin n → Fin m) (f : Fin m → M) :
    ∑ i, f ((sortProfile c).1 i) = ∑ i, f (c i) :=
  Equiv.sum_comp (Tuple.sort c) (fun i => f (c i))

/-- Equality with the identity profile forces the pairing to be the identity. -/
private theorem eq_one_of_affineProfile_eq {r m : ℕ} {bound : 2 * (r + 2) - 1 ≤ m}
    {π : Equiv.Perm (Fin (r + 2))}
    (h : sortProfile (affineIndices bound π) = sortProfile (affineIndices bound 1)) :
    π = 1 := by
  let sq : Fin m → ℝ := fun j => (j.val : ℝ) ^ 2
  have hs := congrArg (fun c : Profile (r + 2) m => ∑ i, sq (c.1 i)) h
  rw [sum_sorted, sum_sorted] at hs
  simp only [sq, affineIndices, Nat.cast_add, Equiv.Perm.one_apply] at hs
  let index : Fin (r + 2) → ℝ := fun i => i.val
  change (∑ i, (index i + index (π i)) ^ 2) =
    (∑ i, (index i + index i) ^ 2) at hs
  have hperm : (∑ i, 2 * index (π i) ^ 2) = ∑ i, 2 * index i ^ 2 :=
    Equiv.sum_comp π (fun i => 2 * index i ^ 2)
  have hsum : ∑ i, (index i - index (π i)) ^ 2 = 0 := by
    have hcalc :
        (∑ i, (index i - index (π i)) ^ 2) + (∑ i, (index i + index (π i)) ^ 2) =
          (∑ i, 2 * index i ^ 2) + (∑ i, 2 * index (π i) ^ 2) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hperm] at hcalc
    rw [hs] at hcalc
    have hsame : (∑ i, (index i + index i) ^ 2) =
        (∑ i, 2 * index i ^ 2) + (∑ i, 2 * index i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← hsame] at hcalc
    linarith
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
    (index i - index (π i)))).mp hsum
  ext i
  have hi : index i = index (π i) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hpoint i (Finset.mem_univ i)))
  change ((i.val : ℝ) = (π i).val) at hi
  exact_mod_cast hi.symm

private abbrev Parity (r : ℕ) (ε : ℤˣ) :=
  {π : Equiv.Perm (Fin (r + 2)) // π.sign = ε}

private def flipParity {r : ℕ} {a b : Fin (r + 2)} (hab : a ≠ b) :
    Parity r 1 ≃ Parity r (-1) := by
  apply Equiv.subtypeEquiv (Equiv.mulRight (Equiv.swap a b))
  intro π
  change π.sign = 1 ↔ (π * Equiv.swap a b).sign = -1
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  exact ((Equiv.mulRight (-1 : ℤˣ)).injective.eq_iff (a := π.sign) (b := 1)).symm

private noncomputable def parityMass {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    (ε : ℤˣ) (c : Profile (r + 2) m) : ℝ :=
  uniformMass (fun π : Parity r ε => sortProfile (affineIndices bound π.1)) c

private theorem parityMass_probability {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    (ε : ℤˣ) [Nonempty (Parity r ε)] : IsProbability (parityMass bound ε) :=
  ⟨fun c => uniformMass_nonneg _ c, sum_uniformMass _⟩

private theorem affine_read_swap {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    {palette : Fin m → ℝ} {start step : ℝ}
    (hp : ∀ i, palette i = start + step * i.val)
    (π σ : Equiv.Perm (Fin (r + 2))) :
    read palette (affineIndices bound (π * Equiv.swap (σ 0) (σ 1))) σ =
      read palette (affineIndices bound π) σ := by
  apply Prod.ext
  · simp only [read, hp, affineIndices, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Nat.cast_add]
    ring
  · funext i
    have h0 : i.succ.succ ≠ 0 := (Fin.succ_pos i.succ).ne'
    have h1 : i.succ.succ ≠ 1 := (Fin.one_lt_succ_succ i).ne'
    simp only [read, affineIndices, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h0) (σ.injective.ne h1)]

private theorem parity_law_formula {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    (ε : ℤˣ) (palette : Fin m → ℝ) (z : Reading r) :
    law palette (parityMass bound ε) z =
      ((∑ σ : Equiv.Perm (Fin (r + 2)), ∑ π : Parity r ε,
          if read palette (affineIndices bound π.1) σ = z then (1 : ℝ) else 0) /
        Fintype.card (Equiv.Perm (Fin (r + 2)))) / Fintype.card (Parity r ε) := by
  classical
  unfold law parityMass
  rw [sum_uniformMass_mul]
  simp_rw [kernel_sortProfile, kernel, uniformMass, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> simp_all

/-- On an arithmetic-progression palette of at least `2*n - 1` lengths,
distinct probability masses have the same observation law. -/
theorem law_collision_of_affine {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    {palette : Fin m → ℝ} {start step : ℝ}
    (hp : ∀ i, palette i = start + step * i.val) :
    ∃ μ ν : Profile (r + 2) m → ℝ,
      IsProbability μ ∧ IsProbability ν ∧ μ ≠ ν ∧ law palette μ = law palette ν := by
  classical
  let idEven : Parity r 1 := ⟨1, Equiv.Perm.sign_one⟩
  have h01 : (0 : Fin (r + 2)) ≠ 1 := by simp
  let : Nonempty (Parity r 1) := ⟨idEven⟩
  let : Nonempty (Parity r (-1)) := ⟨flipParity h01 idEven⟩
  refine ⟨parityMass bound 1, parityMass bound (-1), parityMass_probability bound _,
    parityMass_probability bound _, ?_, ?_⟩
  · let diagonal := sortProfile (affineIndices bound (1 : Equiv.Perm (Fin (r + 2))))
    have heven : 0 < parityMass bound 1 diagonal :=
      uniformMass_pos (fun π : Parity r 1 => sortProfile (affineIndices bound π.1)) idEven
    have hodd (π : Parity r (-1)) : sortProfile (affineIndices bound π.1) ≠ diagonal := by
      intro h
      have hπ := eq_one_of_affineProfile_eq h
      have hs := π.2
      rw [hπ, Equiv.Perm.sign_one] at hs
      have hone : (1 : ℤˣ) ≠ -1 := by decide
      exact hone hs
    have hz : parityMass bound (-1) diagonal = 0 := by
      simp [parityMass, uniformMass, hodd]
    exact fun h => heven.ne' ((congrFun h diagonal).trans hz)
  · funext z
    rw [parity_law_formula, parity_law_formula, Fintype.card_congr (flipParity h01)]
    congr 2
    apply Finset.sum_congr rfl
    intro σ _
    apply Fintype.sum_equiv (flipParity (σ.injective.ne h01))
    intro π
    have hread := affine_read_swap bound hp π.1 σ
    change (if read palette (affineIndices bound π.1) σ = z then (1 : ℝ) else 0) =
      (if read palette (affineIndices bound (π.1 * Equiv.swap (σ 0) (σ 1))) σ = z
        then 1 else 0)
    rw [hread]

/-- The affine collision persists for the full weighted graph length sequence. -/
theorem spanLaw_collision_of_affine {r m : ℕ} (bound : 2 * (r + 2) - 1 ≤ m)
    {palette : Fin m → ℝ} {start step : ℝ}
    (hp : ∀ i, palette i = start + step * i.val) :
    ∃ μ ν : Profile (r + 2) m → ℝ,
      IsProbability μ ∧ IsProbability ν ∧ μ ≠ ν ∧ spanLaw palette μ = spanLaw palette ν := by
  obtain ⟨μ, ν, hμ, hν, hne, heq⟩ := law_collision_of_affine (r := r) bound hp
  exact ⟨μ, ν, hμ, hν, hne, (spanLaw_eq_iff palette μ ν).mpr heq⟩

/-- The sharp threshold for probability mixtures on strictly increasing
arithmetic-progression palettes. -/
theorem spanLaw_probability_injective_iff_of_affine {r m : ℕ}
    {palette : Fin m → ℝ} {start step : ℝ} (hstep : 0 < step)
    (hp : ∀ i, palette i = start + step * i.val) :
    Function.Injective (fun μ : {μ : Profile (r + 2) m → ℝ // IsProbability μ} =>
      spanLaw palette μ.1) ↔ m ≤ 2 * (r + 2) - 2 := by
  constructor
  · intro h
    by_contra! hlarge
    have bound : 2 * (r + 2) - 1 ≤ m := by omega
    obtain ⟨μ, ν, hμ, hν, hne, heq⟩ := spanLaw_collision_of_affine (r := r) bound hp
    exact hne (congrArg Subtype.val (h (a₁ := ⟨μ, hμ⟩) (a₂ := ⟨ν, hν⟩) heq))
  · intro bound μ ν heq
    apply Subtype.ext
    apply spanLaw_injective _ bound heq
    intro i j hij
    rw [hp, hp]
    have hval : (i.val : ℝ) < j.val := by
      exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_right (mul_lt_mul_of_pos_left hval hstep) start

end LinWeightedStar
