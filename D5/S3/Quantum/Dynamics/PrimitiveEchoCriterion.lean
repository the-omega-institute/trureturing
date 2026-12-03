/- GID: D5/S3/Quantum/Dynamics/PrimitiveEchoCriterion
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PrimitiveEchoCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At an odd coprime denominator exact cancellation is characterized by the squared norm of the primitive seed. -/
import D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion

open Matrix D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
open scoped Matrix

variable {d : ℕ}

/-- Full integer terminal inner product, before either path is normalized. -/
def overlap (a b : ℤ) (v : Vec d) (w : List (Step d)) : ℤ :=
  (paths a b v w).1 ⬝ᵥ (paths a b v w).2

theorem control_pairing (g : Step d) (x y : Vec d) :
    (g.control *ᵥ x) ⬝ᵥ (g.control *ᵥ y) = (2:ℤ)^g.shift * (x ⬝ᵥ y) := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, g.gram, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm y x]

private theorem overlap_step (a b : ℤ) (v : Vec d) (g : Step d) (w : List (Step d)) :
    ∃ z : ℤ, overlap a b v (g :: w) =
      a^2 * 2^g.shift * overlap a b v w + b^2*z := by
  let x := (paths a b v w).1
  let y := (paths a b v w).2
  refine ⟨(g.control *ᵥ x) ⬝ᵥ (g.turn *ᵥ (g.control *ᵥ y)), ?_⟩
  change (g.control *ᵥ x) ⬝ᵥ (a^2 • (g.control *ᵥ y) + b^2 • (g.turn *ᵥ (g.control *ᵥ y))) = _
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, control_pairing]
  change _ = a^2 * 2^g.shift * (x ⬝ᵥ y) + _
  ring

private theorem seed_divides (a b : ℤ) (cop : IsCoprime b a) (odd : IsCoprime b 2)
    (u : Vec d) (w : List (Step d)) (endDiv : b^2 ∣ overlap a b u w) :
    b^2 ∣ (u ⬝ᵥ u) := by
  induction w with
  | nil => exact endDiv
  | cons g w ih =>
    obtain ⟨z,hz⟩ := overlap_step a b u g w
    rw [hz] at endDiv
    have h := (dvd_add_left (dvd_mul_right (b^2) z)).mp endDiv
    exact ih (((cop.pow (m:=2) (n:=2)).mul_right (odd.pow (m:=2) (n:=g.shift))).dvd_of_dvd_mul_left h)

private theorem scale_paths (a b c : ℤ) (u : Vec d) (w : List (Step d)) :
    paths a b (c • u) w = (c • (paths a b u w).1, c • (paths a b u w).2) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [paths, ih, mulVec_smul]
    congr 1
    funext i
    change a^2*(c*_) + b^2*(c*_) = c*(_+_)
    ring

private theorem scale_overlap (a b c : ℤ) (u : Vec d) (w : List (Step d)) :
    overlap a b (c • u) w = c^2 * overlap a b u w := by
  simp only [overlap, scale_paths, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- A single identity control with an integer multiple of the outer product of h with itself. -/
def rankOneGate (z : ℤ) (h : Vec d) : Step d where
  control := 1
  shift := 0
  gram := by simp
  turn := fun i j => z * h i * h j

private theorem rank_one_overlap (a b z : ℤ) (u h : Vec d) (dot : h ⬝ᵥ u = 1) :
    overlap a b u [rankOneGate z h] = a^2*(u ⬝ᵥ u) + b^2*z := by
  have image : (rankOneGate z h).turn *ᵥ u = z • h := by
    have eq : (rankOneGate z h).turn = z • vecMulVec h h := by
      ext i j
      change z*h i*h j=z*(h i*h j)
      ring
    rw [eq]
    rw [smul_mulVec, vecMulVec_mulVec,dot]
    simp
  change ((1:Mat d) *ᵥ u) ⬝ᵥ
    (a^2 • ((1:Mat d) *ᵥ u) + b^2 • ((rankOneGate z h).turn *ᵥ ((1:Mat d) *ᵥ u))) = _
  rw [one_mulVec, image, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_comm u h, dot]
  simp

/-- For any nonzero multiple of a primitive seed, a finite integer echo has zero full
overlap exactly when the denominator squared divides the squared norm of the primitive seed. -/
theorem zero_overlap_iff (a b : ℤ) (cop : IsCoprime b a) (odd : IsCoprime b 2)
    (c : ℤ) (hc : c ≠ 0) (u : Vec d) (primitive : ∃ h : Vec d, h ⬝ᵥ u = 1) :
    (∃ w : List (Step d), overlap a b (c • u) w = 0) ↔ b^2 ∣ (u ⬝ᵥ u) := by
  constructor
  · rintro ⟨w,hw⟩
    rw [scale_overlap] at hw
    exact seed_divides a b cop odd u w (by rw [(mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hc)]; exact dvd_zero _)
  · rintro ⟨t,ht⟩
    obtain ⟨h,hh⟩ := primitive
    refine ⟨[rankOneGate (-(a^2*t)) h],?_⟩
    rw [scale_overlap, rank_one_overlap _ _ _ _ _ hh, ht]
    ring

end D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
