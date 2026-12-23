/- GID: D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite SOS certificates for positive shifts of the box polynomial family. -/

import D5.S3.QuadraticForms.PutinarDegree.BoxFamily
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.QuadraticForms.PutinarDegree.BoxFiniteCertificate

open D5.S3.QuadraticForms.PutinarDegree.BoxFamily
open D5.S3.QuadraticForms.PutinarDegree.ZeroShift

open MvPolynomial
open scoped BigOperators

noncomputable section

private theorem is_sum_sq_square {R : Type*} [CommSemiring R] (q : R) :
    IsSumSq (q ^ 2) := by
  simpa only [pow_two] using IsSumSq.mul_self q

private theorem is_sum_sq_c {σ : Type*} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (C r : MvPolynomial σ ℝ) := by
  rw [← Real.sq_sqrt hr, C_pow]
  exact is_sum_sq_square _

private theorem is_sum_sq_even_power {R : Type*} [CommSemiring R] (t : R) (k : ℕ) :
    IsSumSq ((t ^ 2) ^ k) := by
  rw [← pow_mul t 2 k, Nat.mul_comm 2 k, pow_mul t k 2]
  exact is_sum_sq_square _

/-- The weighted geometric sum after multiplication by `(1 - u)^2`. -/
private theorem weighted_geom_sum {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    u ^ (n + 1) + (1 - u) ^ 2 * (∑ k ∈ Finset.range n, ((k : R) + 1) * u ^ k) =
      1 - ((n : R) + 1) * u ^ n * (1 - u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ u (n + 1)]
    rw [pow_succ u n] at ih ⊢
    linear_combination ih

private theorem square_shift_is_sum_sq_decomposition (δ : ℝ) (hδ : 0 < δ) :
    ∃ q₀ qx qy : SquarePoly,
      IsSumSq q₀ ∧ IsSumSq qx ∧ IsSumSq qy ∧
        squareShift δ = q₀ + qx * generator 0 + qy * generator 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / Real.sqrt δ)
  let m : ℝ := (N : ℝ) + 1
  let c : ℝ := 1 / m
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hc : 0 ≤ c := (one_div_pos.mpr hm).le
  have hc_le : c ≤ Real.sqrt δ := by
    apply (one_div_le hm (Real.sqrt_pos.mpr hδ)).mpr
    exact hN.trans (le_add_of_nonneg_right zero_le_one)
  have hc_sq : c ^ 2 ≤ δ := calc
    c ^ 2 ≤ (Real.sqrt δ) ^ 2 := pow_le_pow_left₀ hc hc_le 2
    _ = δ := Real.sq_sqrt hδ.le
  have hc_mul : c * ((N : ℝ) + 1) = 1 := one_div_mul_cancel hm.ne'
  have hscale : (C c : SquarePoly) * ((N : SquarePoly) + 1) = 1 := by
    simpa only [map_mul, map_add, map_natCast, map_one] using
      congrArg (C : ℝ →+* SquarePoly) hc_mul
  have hcPoly : IsSumSq (C c : SquarePoly) := is_sum_sq_c hc

  let tail (t : SquarePoly) : SquarePoly := (t ^ 2) ^ N * (1 - t ^ 2)
  let geomPart (t : SquarePoly) : SquarePoly :=
    (1 - t ^ 2) ^ 2 * (∑ k ∈ Finset.range N, (t ^ 2) ^ k)
  have hsplit (t : SquarePoly) : tail t + geomPart t = 1 - t ^ 2 := by
    dsimp only [tail, geomPart]
    rw [pow_two (1 - t ^ 2), mul_assoc (1 - t ^ 2), mul_neg_geom_sum]
    ring
  have hgeom (t : SquarePoly) : IsSumSq (geomPart t) := by
    apply (is_sum_sq_square (1 - t ^ 2)).mul
    exact IsSumSq.sum fun k _ => is_sum_sq_even_power t k
  have hrem (t : SquarePoly) : IsSumSq (C c - tail t) := by
    have hweighted :
        C c - tail t =
          C c * ((t ^ 2) ^ (N + 1) +
            (1 - t ^ 2) ^ 2 * (∑ k ∈ Finset.range N, ((k : SquarePoly) + 1) * (t ^ 2) ^ k)) := by
      calc
        C c - tail t =
            C c * (1 - ((N : SquarePoly) + 1) * (t ^ 2) ^ N * (1 - t ^ 2)) := by
          dsimp only [tail]
          rw [mul_sub (C c : SquarePoly), mul_one]
          linear_combination ((t ^ 2) ^ N * (1 - t ^ 2)) * hscale
        _ = _ := congrArg (fun p : SquarePoly => C c * p)
          (weighted_geom_sum (t ^ 2) N).symm
    rw [hweighted]
    apply hcPoly.mul
    apply (is_sum_sq_even_power t (N + 1)).add
    apply (is_sum_sq_square (1 - t ^ 2)).mul
    apply IsSumSq.sum
    intro k _
    exact ((IsSumSq.natCast k).add IsSumSq.one).mul (is_sum_sq_even_power t k)

  let x : SquarePoly := X 0
  let y : SquarePoly := X 1
  refine ⟨geomPart x * geomPart y + (C c - tail x) * (C c - tail y) + C (δ - c ^ 2),
    (x ^ 2) ^ N * (geomPart y + C c), (y ^ 2) ^ N * (geomPart x + C c),
    (((hgeom x).mul (hgeom y)).add ((hrem x).mul (hrem y))).add
      (is_sum_sq_c (sub_nonneg.mpr hc_sq)),
    (is_sum_sq_even_power x N).mul ((hgeom y).add hcPoly),
    (is_sum_sq_even_power y N).mul ((hgeom x).add hcPoly), ?_⟩
  change (1 - x ^ 2) * (1 - y ^ 2) + C δ =
    geomPart x * geomPart y + (C c - tail x) * (C c - tail y) + C (δ - c ^ 2) +
      (x ^ 2) ^ N * (geomPart y + C c) * (1 - x ^ 2) +
      (y ^ 2) ^ N * (geomPart x + C c) * (1 - y ^ 2)
  calc
    _ = (tail x + geomPart x) * (tail y + geomPart y) + C δ := by
      rw [hsplit x, hsplit y]
    _ = _ := by
      simp only [tail, map_sub, C_pow]
      ring

/-- A positive shift admits a finite SOS certificate for the box family. -/
theorem box_family_has_finite_certificate (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ d : ℕ, PutinarAtMost boxGenerators d (boxFamily ε δ) := by
  obtain ⟨q₀, qx, qy, hq₀, hqx, hqy, hq⟩ := square_shift_is_sum_sq_decomposition δ hδ
  let lift : SquarePoly →+* BoxPoly := (rename Fin.castSucc).toRingHom
  have hlift_C (r : ℝ) : lift (C r) = C r := rename_C Fin.castSucc r
  have hlift_x : lift (generator 0) = boxGenerators 0 := by
    change rename Fin.castSucc (1 - (X 0 : SquarePoly) ^ 2) = 1 - (X 0 : BoxPoly) ^ 2
    simp only [map_sub, map_one, map_pow, rename_X]
    rfl
  have hlift_y : lift (generator 1) = boxGenerators 1 := by
    change rename Fin.castSucc (1 - (X 1 : SquarePoly) ^ 2) = 1 - (X 1 : BoxPoly) ^ 2
    simp only [map_sub, map_one, map_pow, rename_X]
    rfl
  have hface :
      boxGenerators 0 * boxGenerators 1 + C δ =
        lift q₀ + lift qx * boxGenerators 0 + lift qy * boxGenerators 1 := by
    simpa only [squareShift, map_add, map_mul, hlift_C, hlift_x, hlift_y] using
      congrArg (fun p : SquarePoly => lift p) hq

  let z : BoxPoly := X 2
  let s₀ : BoxPoly := C ε * (1 - z) ^ 2 * (X 0 ^ 2 + X 1 ^ 2) + z ^ 2 * lift q₀
  let sx : BoxPoly := z ^ 2 * lift qx
  let sy : BoxPoly := z ^ 2 * lift qy
  let weight : Fin 3 → BoxPoly := ![sx, sy, 1]
  have hz := is_sum_sq_square z
  have hs₀ : IsSumSq s₀ := by
    have hxy := (is_sum_sq_square (X 0 : BoxPoly)).add (is_sum_sq_square (X 1 : BoxPoly))
    exact (((is_sum_sq_c hε).mul (is_sum_sq_square (1 - z))).mul hxy).add
      (hz.mul (is_sum_sq_map_ring_hom lift hq₀))
  have hsx : IsSumSq sx := hz.mul (is_sum_sq_map_ring_hom lift hqx)
  have hsy : IsSumSq sy := hz.mul (is_sum_sq_map_ring_hom lift hqy)
  have hw (i : Fin 3) : IsSumSq (weight i) := by
    fin_cases i
    · exact hsx
    · exact hsy
    · exact IsSumSq.one

  refine exists_putinar_at_most_of_sos hs₀ hw ?_
  rw [Fin.sum_univ_three]
  change boxFamily ε δ =
    s₀ + (sx * boxGenerators 0 + sy * boxGenerators 1 + 1 * boxGenerators 2)
  simp only [boxFamily, hface, s₀, sx, sy, z]
  ring

end

end D5.S3.QuadraticForms.PutinarDegree.BoxFiniteCertificate
