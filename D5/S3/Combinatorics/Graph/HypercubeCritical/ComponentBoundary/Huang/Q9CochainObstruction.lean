/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction.claim; result=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction.q9_cochain_obstruction; claim=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction.claim
   digest: A signed cochain bound excludes a 22-term rank-three ternary filling of three times P12-128. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9MixedPotential

/-! Signed adjunction bounds a ternary filling by its support size plus twice
its number of supported exceptional columns. The P12-128 target is defined
using the actual lower boundary; its certificate has only three exceptional
rank-three columns. This excludes the specified filling, without classifying
other a=12 targets or resolving Hong--Wu--Xia Problem 2. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9CochainObstruction

open Q9IntegerBallObstruction Q9IntegerBallOrbit Q9MixedPotential
open scoped BigOperators

/-- Number of nonzero coefficients, expressed as an integer. -/
def supportCount (f : Mask → ℤ) : ℤ :=
  fillingCost (fun _ => 1) f

private def exceptionalCount (E : Finset Mask) (f : Mask → ℤ) : ℤ :=
  ∑ q : Mask, if f q = 0 then 0 else if q ∈ E then 1 else 0

private def columnPrice (E : Finset Mask) (q : Mask) : ℤ :=
  if q ∈ E then 3 else 1

private theorem cost_identity (E : Finset Mask) (f : Mask → ℤ) :
    fillingCost (columnPrice E) f = supportCount f + 2 * exceptionalCount E f := by
  unfold supportCount fillingCost exceptionalCount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hz : f q = 0 <;> by_cases he : q ∈ E <;>
    simp [columnPrice, hz, he]

private theorem exceptional_count_le_card (E : Finset Mask) (f : Mask → ℤ) :
    exceptionalCount E f ≤ (E.card : ℤ) := by
  have hfilter : (Finset.univ.filter (fun q : Mask => q ∈ E)) = E := by
    ext q
    simp
  calc
    exceptionalCount E f ≤ ∑ q : Mask, if q ∈ E then (1 : ℤ) else 0 := by
      unfold exceptionalCount
      apply Finset.sum_le_sum
      intro q _
      by_cases hz : f q = 0 <;> by_cases he : q ∈ E <;> simp [hz, he]
    _ = (E.card : ℤ) := by
      rw [← Finset.sum_filter, hfilter]
      simp

/-- A cochain with absolute column bounds one and three gives an integer
filling bound. The cochain, target, scale, and exceptional set are arbitrary;
only the actual rank-three columns used by a ternary filling are charged. -/
private theorem signed_cochain_bound (w P f : Mask → ℤ) (E : Finset Mask) (k : ℤ)
    (hf : Ternary f) (hrank : ∀ q, f q ≠ 0 → rank q = 3)
    (hcolumn : ∀ q, rank q = 3 →
      -columnPrice E q ≤ upperBoundary w q ∧ upperBoundary w q ≤ columnPrice E q)
    (hboundary : ∀ m, lowerBoundary f m = k * P m) :
    k * (∑ m : Mask, w m * P m) ≤ supportCount f + 2 * exceptionalCount E f := by
  have hsum : (∑ q : Mask, f q * upperBoundary w q) ≤ fillingCost (columnPrice E) f := by
    unfold fillingCost
    apply Finset.sum_le_sum
    intro q _
    by_cases hz : f q = 0
    · simp only [hz, zero_mul, ite_true, le_refl]
    · have hc := hcolumn q (hrank q hz)
      simp only [if_neg hz]
      rcases hf q with h | h | h
      · rw [h, neg_one_mul]
        omega
      · exact False.elim (hz h)
      · rw [h, one_mul]
        exact hc.2
  have hpair : (∑ m : Mask, w m * lowerBoundary f m) =
      k * (∑ m : Mask, w m * P m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [hboundary m]
    ac_rfl
  calc
    k * (∑ m : Mask, w m * P m) = ∑ m : Mask, w m * lowerBoundary f m := hpair.symm
    _ = ∑ q : Mask, f q * upperBoundary w q := lower_boundary_pairing w f
    _ ≤ fillingCost (columnPrice E) f := hsum
    _ = supportCount f + 2 * exceptionalCount E f := cost_identity E f

/-- The actual boundary of the sum of the four unit triples
`[012]`, `[345]`, `[678]`, and `[036]`, namely P12-128. -/
def p12_128 (m : Mask) : ℤ :=
  lowerBoundary (fun q => delta (tripleMask 0 1 2) q + delta (tripleMask 3 4 5) q +
    delta (tripleMask 6 7 8) q + delta (tripleMask 0 3 6) q) m

/-- The three directed block cycles have signs `+,-,+` in the sorted pair
basis. All nine edges from the first block to the third have coefficient
`-1`; all remaining masks have coefficient zero. -/
def certificate (m : Mask) : ℤ :=
  if m.val = 3 ∨ m.val = 6 ∨ m.val = 24 ∨ m.val = 48 ∨
      m.val = 192 ∨ m.val = 384 then 1 else
    if m.val = 5 ∨ m.val = 40 ∨ m.val = 320 ∨
        m.val = 65 ∨ m.val = 129 ∨ m.val = 257 ∨
        m.val = 66 ∨ m.val = 130 ∨ m.val = 258 ∨
        m.val = 68 ∨ m.val = 132 ∨ m.val = 260 then -1 else 0

private def blockTriangles : Finset Mask :=
  {tripleMask 0 1 2, tripleMask 3 4 5, tripleMask 6 7 8}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem certificate_pairing : (∑ m : Mask, certificate m * p12_128 m) = 10 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Exact absolute prices: three on precisely the block masks 7, 56, 448,
and one on each of the other 81 rank-three masks. -/
private theorem certificate_column_prices : ∀ q : Mask, rank q = 3 →
    |upperBoundary certificate q| = columnPrice blockTriangles q := by
  intro q
  fin_cases q <;> decide +kernel

private theorem block_triangles_card : blockTriangles.card = 3 := by
  decide +kernel

/-- Existence of an actual 22-term ternary rank-three filling `DT = 3P`,
with no facet restriction or certificate assumption. -/
def claim : Prop :=
  ∃ T : Mask → ℤ, Ternary T ∧
    (∀ q, T q ≠ 0 → rank q = 3) ∧
    (∀ m, lowerBoundary T m = 3 * p12_128 m) ∧
    supportCount T = 22

/-- P12-128 has no 22-term ternary rank-three filling of three times its
actual signed boundary: the certificate would require `30 ≤ 28`. -/
theorem q9_cochain_obstruction : ¬ claim := by
  rintro ⟨T, hT, hrank, hboundary, hN⟩
  have hcolumn (q : Mask) (hq : rank q = 3) :
      -columnPrice blockTriangles q ≤ upperBoundary certificate q ∧
        upperBoundary certificate q ≤ columnPrice blockTriangles q :=
    abs_le.mp (le_of_eq (certificate_column_prices q hq))
  have hb := signed_cochain_bound certificate p12_128 T blockTriangles 3
    hT hrank hcolumn hboundary
  have hr := exceptional_count_le_card blockTriangles T
  rw [block_triangles_card] at hr
  rw [certificate_pairing, hN] at hb
  norm_num at hr hb
  omega

end Q9CochainObstruction
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
