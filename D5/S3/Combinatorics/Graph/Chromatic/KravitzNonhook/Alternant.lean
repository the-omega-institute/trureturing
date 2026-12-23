/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Vandermonde]
   utility: none
   digest: A partition transfer gives a negative Vandermonde coefficient. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Chromatic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The exact negative coefficient for Kravitz's shore transfer

The determinant is written with exponent rows and variable columns,
so its `σ` term contributes `δ (σ i)` to variable `i`.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

/-- The alternant with exponent vector `a`. -/
noncomputable def alternant (a : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  (Matrix.of fun i j => (X j : MvPolynomial (Fin n) ℤ) ^ a i).det

/-- The staircase exponent in `n` variables. -/
def delta (i : Fin n) : ℕ := n - 1 - i

/-- The descending Vandermonde determinant. -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  alternant (delta (n := n))

theorem alternant_sum (a : Fin n → ℕ) :
    alternant a = ∑ σ : Equiv.Perm (Fin n),
      monomial (exponent (a ∘ σ)) (Equiv.Perm.sign σ : ℤ) := by
  rw [alternant, Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [prod_X_pow]
  have he : Finsupp.indicator univ (fun i _ => a (σ i)) = exponent (a ∘ σ) := by
    ext i
    simp
  rw [he]
  simp [monomial_eq]

private theorem monomial_shift_match {lam shore : Fin n → ℕ}
    (σ τ : Equiv.Perm (Fin n)) :
    exponent (delta ∘ σ) + exponent (shore ∘ τ) = exponent (fun i => lam i + delta i) ↔
      ∀ i, displaced (fun i => (lam i : ℤ)) σ i = (shore (τ i) : ℤ) := by
  have hdelta (i : Fin n) : (delta i : ℤ) = (n : ℤ) - 1 - i.val := by
    have hi := i.isLt
    unfold delta
    omega
  constructor
  · intro h i
    have hi := congrArg (fun e : Fin n →₀ ℕ => e i) h
    simp only [Finsupp.add_apply, exponent_apply, Function.comp_apply] at hi
    have hi' : ((delta (σ i) : ℕ) : ℤ) + shore (τ i) = (lam i : ℤ) + delta i := by
      exact_mod_cast hi
    rw [hdelta (σ i), hdelta i] at hi'
    change (lam i : ℤ) + ((σ i).val : ℤ) - i.val = _
    omega
  · intro h
    ext i
    simp only [Finsupp.add_apply, exponent_apply, Function.comp_apply]
    have hi := h i
    change (lam i : ℤ) + ((σ i).val : ℤ) - i.val = _ at hi
    have hi' : ((delta (σ i) : ℕ) : ℤ) + shore (τ i) = (lam i : ℤ) + delta i := by
      rw [hdelta (σ i), hdelta i]
      omega
    exact_mod_cast hi'

private theorem coeff_alternant_term {lam shore : Fin n → ℕ} (hshore : ∀ i, 0 < shore i)
    (σ : Equiv.Perm (Fin n)) :
    (monomial (exponent (delta ∘ σ)) (Equiv.Perm.sign σ : ℤ) *
        chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) n).coeff (exponent (fun i => lam i + delta i)) =
      if ∃ τ : Equiv.Perm (Fin n),
          ∀ i, displaced (fun j => (lam j : ℤ)) σ i = (shore (τ i) : ℤ) then
        (Equiv.Perm.sign σ : ℤ) * (multiplicityFactor shore : ℤ) else 0 := by
  classical
  rw [chromatic_multipartite hshore, mul_sum, coeff_sum]
  simp only [monomial_mul_monomial, mul_one, coeff_monomial, monomial_shift_match]
  let P : Equiv.Perm (Fin n) → Prop := fun τ => ∀ i,
    displaced (fun j => (lam j : ℤ)) σ i = (shore (τ i) : ℤ)
  change (∑ τ, if P τ then (Equiv.Perm.sign σ : ℤ) else 0) = _
  by_cases hex : ∃ τ, P τ
  · obtain ⟨τ, hτ⟩ := hex
    rw [ite_eq_left ⟨τ, hτ⟩, ← matching_count τ, Fintype.card_subtype]
    have he (ρ : Equiv.Perm (Fin n)) : P ρ ↔ shore ∘ ρ = shore ∘ τ := by
      constructor
      · intro hρ
        funext i
        exact_mod_cast ((hρ i).symm.trans (hτ i))
      · intro hρ i
        rw [hτ i]
        exact_mod_cast (congrFun hρ i).symm
    simp_rw [he]
    rw [← sum_filter, sum_const]
    simp [mul_comm]
  · rw [ite_eq_right hex]
    exact sum_eq_zero fun τ _ => ite_eq_right (fun h => hex ⟨τ, h⟩)

private def adjacentRight {l r : Fin n} (i : {i // i ∈ Ico l r}) : Fin n :=
  ⟨i.val.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (mem_Ico.mp i.property).2) r.isLt⟩

private theorem left_lt_adjacentRight {l r : Fin n} (i : {i // i ∈ Ico l r}) :
    i.val < adjacentRight i :=
  Nat.lt_succ_self _

private def adjacentSwaps (l r : Fin n) :
    {i // i ∈ Ico l r} ↪ Equiv.Perm (Fin n) where
  toFun i := Equiv.swap i.val (adjacentRight i)
  inj' := by
    intro i j he
    apply Subtype.ext
    by_contra hij
    change Equiv.swap i.val (adjacentRight i) = Equiv.swap j.val (adjacentRight j) at he
    have hi : i.val = adjacentRight j := by
      by_contra hi
      have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ i.val) he
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hi] at h
      exact (left_lt_adjacentRight i).ne h.symm
    have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ i.val) he
    rw [Equiv.swap_apply_left, hi, Equiv.swap_apply_right] at h
    have hil := left_lt_adjacentRight i
    have hjl := left_lt_adjacentRight j
    rw [h] at hil
    exact (hjl.trans_eq hi.symm).not_gt hil

private theorem mem_adjacentSwaps {l r : Fin n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ (Ico l r).attach.map (adjacentSwaps l r) ↔
      ∃ i j : Fin n, l ≤ i ∧ j ≤ r ∧ j.val = i.val + 1 ∧ σ = Equiv.swap i j := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact ⟨i.val, adjacentRight i, (mem_Ico.mp i.property).1,
      Nat.succ_le_of_lt (mem_Ico.mp i.property).2, rfl, rfl⟩
  · rintro ⟨i, j, hi, hj, hadj, rfl⟩
    have hij : i < j := by change i.val < j.val; omega
    let a : {i // i ∈ Ico l r} := ⟨i, mem_Ico.mpr ⟨hi, hij.trans_le hj⟩⟩
    exact mem_map.mpr ⟨a, mem_attach _ _, congrArg (Equiv.swap i) (Fin.ext hadj.symm)⟩

private theorem sign_adjacentSwaps {l r : Fin n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ (Ico l r).attach.map (adjacentSwaps l r)) :
    (Equiv.Perm.sign σ : ℤ) = -1 := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hσ
  change (Equiv.Perm.sign (Equiv.swap i.val (adjacentRight i)) : ℤ) = -1
  rw [Equiv.Perm.sign_swap (left_lt_adjacentRight i).ne]
  rfl

/-- The exact Vandermonde coefficient for a valid transfer. In a repeated block,
`r - l` is the number of adjacent transpositions. For adjacent endpoints it is one. -/
theorem coeff_vandermonde_chromatic {lam shore : Fin n → ℕ} {l r : Fin n}
    (hlr : l < r) (hlam : Antitone lam) (hshore : Antitone shore)
    (hpos : ∀ i, 0 < shore i)
    (htransfer : ∀ i, (shore i : ℤ) = transfer (fun j => (lam j : ℤ)) l r i)
    (hblock : (∀ i, l ≤ i → i ≤ r → lam i = lam l) ∨ r.val = l.val + 1) :
    (vandermonde n * chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) n).coeff
        (exponent fun i => lam i + delta i) =
      -((r.val - l.val : ℕ) : ℤ) * (multiplicityFactor shore : ℤ) := by
  classical
  rw [vandermonde, alternant_sum, sum_mul, coeff_sum]
  simp_rw [coeff_alternant_term hpos, htransfer]
  have hμ : Antitone (transfer (fun j => (lam j : ℤ)) l r) := fun i j hij => by
    rw [← htransfer, ← htransfer]
    exact_mod_cast hshore hij
  have hπ := contributing_permutations hlr
    (fun i j hij => Int.ofNat_le.mpr (hlam hij)) hμ
    (hblock.imp (fun h i hi hj => congrArg Nat.cast (h i hi hj)) id)
  simp_rw [hπ, ← mem_adjacentSwaps]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hs := sum_congr (rfl : (Ico l r).attach.map (adjacentSwaps l r) = _)
    (fun σ hσ => congrArg (fun z : ℤ => z * (multiplicityFactor shore : ℤ))
      (sign_adjacentSwaps hσ))
  rw [hs, sum_const, card_map, card_attach, Fin.card_Ico]
  simp [mul_neg]

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
