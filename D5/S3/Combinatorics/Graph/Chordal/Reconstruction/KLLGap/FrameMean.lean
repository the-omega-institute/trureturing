/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/FrameMean
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Correlation energy bounds the Gram and squared distance of cluster means. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

/-! # Weighted means of frame clusters -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- The coordinates of the mean of a finite weighted family. -/
def frameMean {I : Type*} [Fintype I] {d : ℕ}
    (p : I → ℝ) (x : I → Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ i, p i * x i a

/-- A Gram entry of two means is the mean correlation between their inputs. -/
theorem dot_frameMean {I : Type*} [Fintype I] {d : ℕ}
    (p q : I → ℝ) (x y : I → Fin d → ℝ) :
    dot (frameMean p x) (frameMean q y) =
      ∑ i, ∑ j, p i * q j * dot (x i) (y j) := by
  unfold dot frameMean
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun a _ => by ring

private theorem dot_frameMean_right {I : Type*} [Fintype I] {d : ℕ}
    (p : I → ℝ) (x : I → Fin d → ℝ) (y : Fin d → ℝ) :
    dot y (frameMean p x) = ∑ i, p i * dot y (x i) := by
  unfold dot frameMean
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

private theorem jensen_square {I : Type*} [Fintype I]
    (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    (∑ i, p i * f i)^2 ≤ ∑ i, p i * (f i)^2 := by
  let m := ∑ i, p i * f i
  have h : 0 ≤ ∑ i, p i * (f i - m)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have he (i : I) : p i * (f i - m)^2 =
      p i * (f i)^2 - 2*m*(p i*f i) + p i*m^2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hm, one_mul] at h
  change _ - 2*m*m + m^2 ≥ 0 at h
  change m^2 ≤ _
  nlinarith only [h]

/-- A squared error in a mean Gram entry is bounded by the weighted
mean of the squared errors in its input correlations. -/
theorem dot_frameMean_error {I : Type*} [Fintype I] {d : ℕ}
    (p q : I → ℝ) (x : I → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, p i = 1) (ht : ∑ i, q i = 1) (b : ℝ) :
    (dot (frameMean p x) (frameMean q x) - b)^2 ≤
      ∑ i, ∑ j, p i * q j * (dot (x i) (x j) - b)^2 := by
  let r (ij : I × I) := p ij.1 * q ij.2
  have hmass : ∑ ij, r ij = 1 := by
    simp only [r, Fintype.sum_prod_type, ← mul_sum, ht, mul_one, hs]
  have hm (i : I) : (∑ j, p i * q j) = p i := by
    rw [← mul_sum, ht, mul_one]
  have ha : (∑ i, ∑ j, p i * q j) = 1 := by simp only [hm, hs]
  have he : (∑ i, ∑ j, p i * q j * (dot (x i) (x j) - b)) =
      dot (frameMean p x) (frameMean q x) - b := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha, one_mul, dot_frameMean]
  have hh := jensen_square r (fun ij => dot (x ij.1) (x ij.2) - b)
    (fun ij => mul_nonneg (hp ij.1) (hq ij.2)) hmass
  simpa only [r, Fintype.sum_prod_type, he] using hh

private theorem dot_sub_square {d : ℕ} (x y : Fin d → ℝ) :
    dot (x-y) (x-y) = dot x x - 2*dot x y + dot y y := by
  unfold dot
  rw [mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring

/-- The variance of a unit-vector cluster equals its mean correlation deficit.
Moving its reference vector away from the mean adds the squared displacement. -/
theorem frameMean_variance {I : Type*} [Fintype I] {d : ℕ}
    (p : I → ℝ) (x : I → Fin d → ℝ) (z : Fin d → ℝ)
    (hm : ∑ i, p i = 1) (hu : ∀ i, dot (x i) (x i) = 1) :
    (∑ i, p i * dot (x i-z) (x i-z)) =
      (∑ i, ∑ j, p i*p j*(1-dot (x i) (x j))) +
        dot (frameMean p x-z) (frameMean p x-z) := by
  have hcomm (a b : Fin d → ℝ) : dot a b = dot b a := by
    unfold dot
    exact sum_congr rfl fun a _ => mul_comm _ _
  have hdot : (∑ i, p i * dot (x i) z) = dot (frameMean p x) z := by
    calc
      _ = ∑ i, p i * dot z (x i) := sum_congr rfl fun i _ => by rw [hcomm (x i) z]
      _ = dot z (frameMean p x) := (dot_frameMean_right _ _ _).symm
      _ = _ := hcomm _ _
  have hmean : (∑ i, ∑ j, p i * p j * (1 - dot (x i) (x j))) =
      1 - dot (frameMean p x) (frameMean p x) := by
    simp only [mul_sub, sum_sub_distrib, mul_one, ← mul_sum, hm, dot_frameMean]
  rw [hmean, dot_sub_square]
  simp only [dot_sub_square, hu, mul_add, mul_sub, mul_one, sum_add_distrib,
    sum_sub_distrib, ← sum_mul, hm, one_mul]
  rw [show (∑ i, p i * (2 * dot (x i) z)) = 2 * dot (frameMean p x) z by
    rw [← hdot, mul_sum]
    exact sum_congr rfl fun i _ => by ring]
  ring

end KLLChordalGap
