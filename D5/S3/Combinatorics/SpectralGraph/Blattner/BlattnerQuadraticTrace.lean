/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticTrace
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticTrace
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Trace for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSpectralDecimation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedFold
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerPairCancellation

section

open Matrix Polynomial
open BlattnerDecimation BlattnerBounds
open scoped BigOperators

namespace BlattnerDefects

/-- Reflection about the central retained vertex. The half-length is q+1.
The diagonal only needs reflection of its squares, which follows from the
signed reflection in equation (1). Edge indices start at zero. -/
structure Reflection (s : ℕ → ℤ) (q : ℕ) : Prop where
  center : diagonalWeight s (q+1) = 0
  diagonal : ∀ i < q+1, diagonalWeight s (2*(q+1)-i)^2 = diagonalWeight s i^2
  edge : ∀ i < q, edgeProduct s (2*(q+1)-1-i) = -edgeProduct s i
  centerEdges : edgeProduct s (q+1) = edgeProduct s q

/-- Equation (1) of the reduction, with the vertex and edge labels shifted by one. -/
theorem reflection_of_equation_one (s : ℕ → ℤ) (q : ℕ)
    (hcenter : diagonalWeight s (q+1) = 0)
    (hdiag : ∀ i < q+1, diagonalWeight s (2*(q+1)-i) =
      (-1 : ℤ)^(i+1) * diagonalWeight s i)
    (hedge : ∀ i < q, edgeProduct s (2*(q+1)-1-i) = -edgeProduct s i)
    (hcentralEdges : edgeProduct s (q+1) = edgeProduct s q) :
    Reflection s q := by
  refine ⟨hcenter, ?_, hedge, hcentralEdges⟩
  intro i hi
  rw [hdiag i hi, mul_pow, ← pow_mul, Nat.mul_comm (i+1) 2, pow_mul]
  norm_num

def defectCount (s : ℕ → ℤ) (r : ℕ) : ℕ :=
  ((Finset.range r).filter fun i => diagonalWeight s i ≠ 0).card

noncomputable def pathWeight (s : ℕ → ℤ) (i : ℕ) : ℂ :=
  if s i = 1 then Complex.I else 1

theorem pathWeight_norm (s : ℕ → ℤ) (i : ℕ) : ‖pathWeight s i‖ = 1 := by
  unfold pathWeight
  split <;> simp

theorem pathWeight_sq (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    pathWeight s i ^ 2 = -(s i : ℂ) := by
  rcases hs i with hi | hi <;> norm_num [pathWeight, hi, Complex.I_sq]

private theorem sum_range_add_reverse {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (l r : ℕ) :
    (∑ i ∈ Finset.range (l+r), f i) =
      (∑ i ∈ Finset.range l, f i) +
        ∑ i ∈ Finset.range r, f (l+r-1-i) := by
  rw [Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (l+i)) r]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  omega

private theorem diagonal_sum (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (q : ℕ) (hr : Reflection s q) :
    (∑ i ∈ Finset.range (2*(q+1)+1), diagonalWeight s i ^ 2) =
      8 * (defectCount s (q+1) : ℤ) := by
  have hleft :
      (∑ i ∈ Finset.range (q+1), diagonalWeight s i ^ 2) =
        4 * (defectCount s (q+1) : ℤ) := by
    have hsquare (i : ℕ) : diagonalWeight s i ^ 2 =
        4 * (if diagonalWeight s i ≠ 0 then 1 else 0) := by
      rcases hs (2*i) with h₀ | h₀ <;> rcases hs (2*i+1) with h₁ | h₁ <;>
        norm_num [diagonalWeight, h₀, h₁]
    simp_rw [hsquare, ← Finset.mul_sum, Finset.sum_boole, defectCount]
  have hright :
      (∑ i ∈ Finset.range (q+1), diagonalWeight s ((q+1+1)+(q+1)-1-i) ^ 2) =
        ∑ i ∈ Finset.range (q+1), diagonalWeight s i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show q+1+1+(q+1)-1-i = 2*(q+1)-i by omega]
    exact hr.diagonal i (Finset.mem_range.mp hi)
  rw [show 2*(q+1)+1 = (q+1+1)+(q+1) by omega, sum_range_add_reverse,
    Finset.sum_range_succ, hr.center, hright, hleft]
  ring

private theorem edge_sum (s : ℕ → ℤ) (q : ℕ) (hr : Reflection s q) :
    (∑ i ∈ Finset.range (2*(q+1)), edgeProduct s i) = 2 * edgeProduct s q := by
  have hright :
      (∑ i ∈ Finset.range q, edgeProduct s (q+1+1+q-1-i)) =
        -(∑ i ∈ Finset.range q, edgeProduct s i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show q+1+1+q-1-i = 2*(q+1)-1-i by omega]
    exact hr.edge i (Finset.mem_range.mp hi)
  rw [show 2*(q+1) = (q+1+1)+q by omega, sum_range_add_reverse,
    Finset.sum_range_succ _ (q+1), Finset.sum_range_succ _ q, hr.centerEdges, hright]
  ring

/-- Equation (3) for the same decimated matrix as in the determinant bridge. -/
theorem trace_sq_eq_defects (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (q : ℕ) (hr : Reflection s q) :
    (decimated (pathWeight s) (2*(q+1)+1) ^ 2).trace =
      8 * (defectCount s (q+1) : ℂ) + 4 * (↑(edgeProduct (R := ℤ) s q) : ℂ) := by
  let sc : ℕ → ℂ := fun i => (s i : ℂ)
  have hd (i : ℕ) : diagonalWeight sc i = (↑(diagonalWeight (R := ℤ) s i) : ℂ) := by
    simp [sc, diagonalWeight]
  have he (i : ℕ) : edgeProduct sc i = (↑(edgeProduct (R := ℤ) s i) : ℂ) := by
    simp [sc, edgeProduct]
  rw [trace_sq_path (pathWeight s) sc (pathWeight_sq s hs)]
  simp_rw [hd, he]
  rw [Fin.sum_univ_eq_sum_range (fun i => (↑(diagonalWeight (R := ℤ) s i) : ℂ) ^ 2),
    Fin.sum_univ_eq_sum_range (fun i => (↑(edgeProduct (R := ℤ) s i) : ℂ))]
  have hd' := congrArg (fun z : ℤ => (z : ℂ)) (diagonal_sum s hs q hr)
  have he' := congrArg (fun z : ℤ => (z : ℂ)) (edge_sum s q hr)
  push_cast at hd' he'
  rw [hd', he']
  ring

private theorem signed_int_map (s : ℕ → ℤ) (n : ℕ) :
    (BlattnerContinuants.signed s 0 n).map (Int.castRingHom ℂ) =
      BlattnerContinuants.signed (fun i => (s i : ℂ)) 0 n := by
  rw [BlattnerContinuants.signed_eq_interval, BlattnerContinuants.signed_eq_interval]
  change (Polynomial.mapRingHom (Int.castRingHom ℂ)) _ = _
  rw [BlattnerContinuants.interval_map]
  simp

/-- The complex reciprocal determinant is the scalar extension of the original
integer matching polynomial. -/
theorem signed_int_eq_charpolyRev (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ℕ) :
    (BlattnerContinuants.signed s 0 (2*h+1)).map (Int.castRingHom ℂ) =
      (decimated (pathWeight s) h).charpolyRev := by
  rw [signed_int_map]
  exact signed_eq_charpolyRev _ _ (pathWeight_sq s hs) _

/-- For the signed path, degree is exactly the number of nonzero eigenvalues
counted with algebraic multiplicity. -/
theorem signed_int_degree_eq_card_nonzero_roots (s : ℕ → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ℕ) :
    (BlattnerContinuants.signed s 0 (2*h+1)).natDegree =
      ((decimated (pathWeight s) h).charpoly.roots.filter (· ≠ 0)).card := by
  rw [BlattnerTrace.card_nonzero_roots, ← signed_int_eq_charpolyRev s hs,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]

/-- The reduced path's degree-at-most-three candidates have at most six left defects. -/
theorem defects_le_six (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (q : ℕ) (hr : Reflection s q)
    (hd : (BlattnerContinuants.signed s 0 (2*(2*(q+1)+1)+1)).natDegree ≤ 3) :
    defectCount s (q+1) ≤ 6 := by
  let E := decimated (pathWeight s) (2*(q+1)+1)
  apply BlattnerTrace.defects_le_six E (defectCount s (q+1)) (edgeProduct s q)
  · rcases hs (2*q+1) with h₀ | h₀ <;> rcases hs (2*(q+1)) with h₁ | h₁ <;>
      norm_num [edgeProduct, h₀, h₁]
  · rw [← BlattnerTrace.card_nonzero_roots, ← signed_int_degree_eq_card_nonzero_roots s hs]
    exact hd
  · intro z hz _
    exact (decimated_root_norm_lt_four _ (pathWeight_norm s) _ z
      (Polynomial.isRoot_of_mem_roots hz)).le
  · exact trace_sq_eq_defects s hs q hr

/-- The defect bound with the dimensions and reflection signs of the reduced path.
Here the original path has 8G−1 vertices, and its left retained half has 2G−1. -/
theorem defects_le_six_of_equation_one (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (G : ℕ) (hG : 0 < G)
    (hcenter : diagonalWeight s (2*G-1) = 0)
    (hdiag : ∀ i < 2*G-1, diagonalWeight s (4*G-2-i) =
      (-1 : ℤ)^(i+1) * diagonalWeight s i)
    (hedge : ∀ i < 2*G-2, edgeProduct s (4*G-3-i) = -edgeProduct s i)
    (hcentralEdges : edgeProduct s (2*G-1) = edgeProduct s (2*G-2))
    (hd : (BlattnerContinuants.signed s 0 (8*G-1)).natDegree ≤ 3) :
    defectCount s (2*G-1) ≤ 6 := by
  let q := 2*G-2
  have hq : q+1 = 2*G-1 := by dsimp [q]; omega
  have hreflect : Reflection s q := by
    apply reflection_of_equation_one s q
    · simpa only [hq] using hcenter
    · rw [hq, show 2*(2*G-1) = 4*G-2 by omega]
      exact hdiag
    · rw [hq, show 2*(2*G-1)-1 = 4*G-3 by omega]
      exact hedge
    · simpa only [hq] using hcentralEdges
  rw [← hq]
  apply defects_le_six s hs q hreflect
  simpa only [hq, show 2*(2*(2*G-1)+1)+1 = 8*G-1 by omega] using hd

end BlattnerDefects

end

section

open Polynomial BlattnerContinuants
open BlattnerBounds (diagonalWeight edgeProduct)

namespace BlattnerAffine

private theorem half_eq_four_mul (K : ℕ) (hK : 3 ≤ K) :
    halfSize K = 4 * 2 ^ (K - 3) := by
  unfold halfSize
  rw [show K - 1 = 2 + (K - 3) by omega, pow_add]
  rfl

private theorem label_period_quadratic (a : Bool) (i : ℕ) :
    Cubic.period a true false (i + 1) = (a ^^ decide (i % 4 < 2)) := by
  rw [← Cubic.period_mod a true false]
  have hi : (i + 1) % 8 = (i % 8 + 1) % 8 := by omega
  rw [hi]
  have h : ∀ (a : Bool) (p : Fin 8),
      Cubic.period a true false ((p.val + 1) % 8) = (a ^^ decide (p.val % 4 < 2)) := by decide
  simpa only [show i % 8 % 4 = i % 4 by omega] using
    h a ⟨i % 8, Nat.mod_lt _ (by decide)⟩

/-- The ordinary reflection law of a quadratic label, including the
central complement. The left edge index is zero-based. -/
theorem quadratic_label_mirror (s : ℕ → ℤ) (K : ℕ) (a : Bool) (hK : 3 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a true false) :
    let G := 2 ^ (K - 3)
    (∀ i < 4 * G - 2, s (8 * G - 3 - i) =
        if (a ^^ decide (i % 4 < 2)) then -s i else s i) ∧
      s (4 * G - 1) = if a then s (4 * G - 2) else -s (4 * G - 2) := by
  dsimp only
  let G := 2 ^ (K - 3)
  change (∀ i < 4 * G - 2, _) ∧ _
  have hhalf : halfSize K = 4 * G := half_eq_four_mul K hK
  have hsize : 2 ^ K = 8 * G := by have := dyadicSize K (by omega); omega
  have hpos : 0 < G := Nat.two_pow_pos _
  have h (i : ℕ) (hi : i < 4 * G - 1) :=
    correctedMismatch_eq_defectBit_of_mod_four_label s K a true false (by omega) hs hl i (by omega)
  constructor
  · intro i hi
    change s (8 * G - 3 - i) = if (a ^^ decide (i % 4 < 2)) then -s i else s i
    have hm := h i (by omega)
    rw [correctedMismatch, hsize, Cubic.defectBit_eq_period, label_period_quadratic,
      ite_eq_right (by omega : i + 1 ≠ halfSize K - 1), add_zero] at hm
    have hsign (j : ℕ) (hj : j < 8 * G - 2) := hs j (by omega)
    cases a <;> by_cases hp : i % 4 < 2 <;>
      rcases hsign i (by omega) with h₁ | h₁ <;>
      rcases hsign (8 * G - 3 - i) (by omega) with h₂ | h₂ <;>
      simp [hp, h₁, h₂, bit] at hm ⊢
  · let i := 4 * G - 2
    have hm := h i (by omega)
    have hindex : 8 * G - 3 - i = 4 * G - 1 := by dsimp [i]; omega
    have hmid : i + 1 = halfSize K - 1 := by dsimp [i]; omega
    have hmod : ¬ i % 4 < 2 := by dsimp [i]; omega
    rw [correctedMismatch, hsize, hindex, ite_eq_left hmid, Cubic.defectBit_eq_period,
      label_period_quadratic] at hm
    have h₁ := hs i (by omega)
    have h₂ := hs (4 * G - 1) (by omega)
    change s (4 * G - 1) = if a then s i else -s i
    cases a <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      simp [hmod, bit, h₁, h₂] at hm ⊢

/-- The reflected diagonal and off-diagonal products after the first
decimation. Only the center depends on the normalization of the sign word. -/
theorem quadratic_reduced_reflection (s : ℕ → ℤ) (G : ℕ) (a : Bool) (hG : 0 < G)
    (hm : ∀ i < 4 * G - 2, s (8 * G - 3 - i) =
      if (a ^^ decide (i % 4 < 2)) then -s i else s i)
    (hc : s (4 * G - 1) = if a then s (4 * G - 2) else -s (4 * G - 2)) :
    diagonalWeight s (2 * G - 1) = (if a then -2 * s (4 * G - 2) else 0) ∧
    (∀ i < 2 * G - 1, diagonalWeight s (4 * G - 2 - i) =
      if (a ^^ decide (i % 2 = 0)) then -diagonalWeight s i else diagonalWeight s i) ∧
    (∀ i < 2 * G - 2, edgeProduct s (4 * G - 3 - i) = -edgeProduct s i) ∧
    edgeProduct s (2 * G - 1) = edgeProduct s (2 * G - 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold diagonalWeight
    rw [show 2 * (2 * G - 1) = 4 * G - 2 by omega,
      show 4 * G - 2 + 1 = 4 * G - 1 by omega, hc]
    cases a
    · simp
    · simp
      ring
  · intro i hi
    unfold diagonalWeight
    rw [show 2 * (4 * G - 2 - i) = 8 * G - 3 - (2 * i + 1) by omega,
      show 8 * G - 3 - (2 * i + 1) + 1 = 8 * G - 3 - 2 * i by omega,
      hm _ (by omega), hm _ (by omega)]
    have h₀ : 2 * i % 4 < 2 ↔ i % 2 = 0 := by omega
    have h₁ : (2 * i + 1) % 4 < 2 ↔ i % 2 = 0 := by omega
    simp only [h₀, h₁]
    split <;> ring
  · intro i hi
    unfold edgeProduct
    rw [show 2 * (4 * G - 3 - i) + 1 = 8 * G - 3 - (2 * (i + 1)) by omega,
      show 2 * (4 * G - 3 - i + 1) = 8 * G - 3 - (2 * i + 1) by omega,
      hm _ (by omega), hm _ (by omega)]
    have h₀ : 2 * (i + 1) % 4 < 2 ↔ i % 2 ≠ 0 := by omega
    have h₁ : (2 * i + 1) % 4 < 2 ↔ i % 2 = 0 := by omega
    simp only [h₀, h₁]
    cases a <;> by_cases he : i % 2 = 0 <;> simp [he] <;> ring
  · unfold edgeProduct
    rw [show 2 * (2 * G - 1) + 1 = 4 * G - 1 by omega,
      show 2 * (2 * G - 1 + 1) = 8 * G - 3 - (4 * G - 3) by omega,
      hm _ (by omega), hc,
      show 2 * (2 * G - 2) + 1 = 4 * G - 3 by omega,
      show 2 * (2 * G - 2 + 1) = 4 * G - 2 by omega]
    have h : (4 * G - 3) % 4 < 2 := by omega
    cases a <;> simp [h] <;> ring

end BlattnerAffine

end

section

open Matrix Polynomial BlattnerContinuants BlattnerDecimation BlattnerBounds BlattnerDefects

namespace BlattnerAffine

private theorem sum_reflect_center {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (n : ℕ) :
    (∑ i ∈ Finset.range (2*n+1), f i) = (∑ i ∈ Finset.range n, f i) + f n +
      ∑ i ∈ Finset.range n, f (2*n-i) := by
  rw [show 2*n+1 = (n+1)+n by omega, Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (n + 1 + i)) n]
  exact Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    congr 1
    omega

private theorem sum_reflect_edges {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (n : ℕ) :
    (∑ i ∈ Finset.range (2*(n+1)), f i) = (∑ i ∈ Finset.range n, f i) + f n + f (n+1) +
      ∑ i ∈ Finset.range n, f (2*n+1-i) := by
  rw [show 2*(n+1) = ((n+1)+1)+n by omega, Finset.sum_range_add,
    Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ n]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (n + 1 + 1 + i)) n]
  exact Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    congr 1
    omega

private theorem diagonal_sum_quadratic (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (G : ℕ) (a : Bool) (hG : 0 < G)
    (hc : diagonalWeight s (2 * G - 1) = (if a then -2 * s (4 * G - 2) else 0))
    (hd : ∀ i < 2 * G - 1, diagonalWeight s (4 * G - 2 - i) =
      if (a ^^ decide (i % 2 = 0)) then -diagonalWeight s i else diagonalWeight s i) :
    (∑ i ∈ Finset.range (4 * G - 1), diagonalWeight s i ^ 2) =
      8 * (defectCount s (2 * G - 1) : ℤ) + 4 * (bit a : ℤ) := by
  have hleft : (∑ i ∈ Finset.range (2 * G - 1), diagonalWeight s i ^ 2) =
      4 * (defectCount s (2 * G - 1) : ℤ) := by
    have eq (i : ℕ) : diagonalWeight s i ^ 2 =
        4 * (if diagonalWeight s i ≠ 0 then 1 else 0) := by
      rcases hs (2 * i) with h₀ | h₀ <;> rcases hs (2 * i + 1) with h₁ | h₁ <;>
        norm_num [diagonalWeight, h₀, h₁]
    simp_rw [eq, ← Finset.mul_sum, Finset.sum_boole, defectCount]
  have hright : (∑ i ∈ Finset.range (2 * G - 1), diagonalWeight s (4 * G - 2 - i) ^ 2) =
      ∑ i ∈ Finset.range (2 * G - 1), diagonalWeight s i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hd i (Finset.mem_range.mp hi)]
    split <;> ring
  have hcenter : diagonalWeight s (2 * G - 1) ^ 2 = 4 * (bit a : ℤ) := by
    rw [hc]
    cases a <;> rcases hs (4 * G - 2) with h | h <;> norm_num [bit, h]
  rw [show 4 * G - 1 = 2 * (2 * G - 1) + 1 by omega, sum_reflect_center, hleft, hcenter,
    show 2 * (2 * G - 1) = 4 * G - 2 by omega, hright, hleft]
  ring

private theorem edge_sum_quadratic (s : ℕ → ℤ) (G : ℕ) (hG : 0 < G)
    (he : ∀ i < 2 * G - 2, edgeProduct s (4 * G - 3 - i) = -edgeProduct s i)
    (hc : edgeProduct s (2 * G - 1) = edgeProduct s (2 * G - 2)) :
    (∑ i ∈ Finset.range (4 * G - 2), edgeProduct s i) =
      2 * edgeProduct s (2 * G - 2) := by
  have hright : (∑ i ∈ Finset.range (2 * G - 2), edgeProduct s (4 * G - 3 - i)) =
      -(∑ i ∈ Finset.range (2 * G - 2), edgeProduct s i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  rw [show 4 * G - 2 = 2 * ((2 * G - 2) + 1) by omega, sum_reflect_edges,
    show 2 * G - 2 + 1 = 2 * G - 1 by omega, hc,
    show 2 * (2 * G - 2) + 1 = 4 * G - 3 by omega, hright]
  ring

/-- Trace square with the central diagonal retained for both quadratic labels. -/
theorem trace_sq_of_quadratic_mirror (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (G : ℕ) (a : Bool) (hG : 0 < G)
    (hm : ∀ i < 4 * G - 2, s (8 * G - 3 - i) =
      if (a ^^ decide (i % 4 < 2)) then -s i else s i)
    (hc : s (4 * G - 1) = if a then s (4 * G - 2) else -s (4 * G - 2)) :
    (decimated (pathWeight s) (4 * G - 1) ^ 2).trace =
      8 * (defectCount s (2 * G - 1) : ℂ) +
        4 * ((bit a : ℂ) + (↑(edgeProduct (R := ℤ) s (2 * G - 2)) : ℂ)) := by
  obtain ⟨hcenter, hdiag, hedge, hec⟩ := quadratic_reduced_reflection s G a hG hm hc
  let t : ℕ → ℂ := fun i => s i
  have hW (i : ℕ) : diagonalWeight t i = (↑(diagonalWeight (R := ℤ) s i) : ℂ) := by
    simp [t, diagonalWeight]
  have hB (i : ℕ) : edgeProduct t i = (↑(edgeProduct (R := ℤ) s i) : ℂ) := by simp [t, edgeProduct]
  have htrace := trace_sq_path (pathWeight s) t (pathWeight_sq s hs) (4 * G - 2)
  simp_rw [hW, hB] at htrace
  rw [Fin.sum_univ_eq_sum_range (fun i => (↑(diagonalWeight s i) : ℂ) ^ 2),
    Fin.sum_univ_eq_sum_range (fun i => (↑(edgeProduct s i) : ℂ)),
    show 4 * G - 2 + 1 = 4 * G - 1 by omega] at htrace
  have hw := congrArg (fun z : ℤ => (z : ℂ)) (diagonal_sum_quadratic s hs G a hG hcenter hdiag)
  have he := congrArg (fun z : ℤ => (z : ℂ)) (edge_sum_quadratic s G hG hedge hec)
  push_cast at hw he
  rw [htrace, hw, he]
  ring

theorem defects_le_six_of_quadratic_mirror (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (G : ℕ) (a : Bool) (hG : 0 < G)
    (hm : ∀ i < 4 * G - 2, s (8 * G - 3 - i) =
      if (a ^^ decide (i % 4 < 2)) then -s i else s i)
    (hc : s (4 * G - 1) = if a then s (4 * G - 2) else -s (4 * G - 2))
    (hd : (signed s 0 (8 * G - 1)).natDegree ≤ 3) :
    defectCount s (2 * G - 1) ≤ 6 := by
  have hsize : 8 * G - 1 = 2 * (4 * G - 1) + 1 := by omega
  apply BlattnerTrace.defects_le_six (decimated (pathWeight s) (4 * G - 1))
    (defectCount s (2 * G - 1)) ((bit a : ℤ) + edgeProduct s (2 * G - 2))
  · rcases hs (2 * (2 * G - 2) + 1) with h₁ | h₁ <;>
      rcases hs (2 * (2 * G - 2 + 1)) with h₂ | h₂ <;>
      cases a <;> norm_num [edgeProduct, bit, h₁, h₂]
  · rw [← BlattnerDefects.signed_int_eq_charpolyRev s hs,
      natDegree_map_eq_of_injective Int.cast_injective, ← hsize]
    exact hd
  · intro z hz _
    exact (decimated_root_norm_lt_four _ (pathWeight_norm s) _ z
      (Polynomial.isRoot_of_mem_roots hz)).le
  · push_cast
    exact trace_sq_of_quadratic_mirror s hs G a hG hm hc

end BlattnerAffine

end
