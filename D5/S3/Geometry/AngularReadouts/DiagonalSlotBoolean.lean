/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBoolean
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBoolean
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed diagonal-slot interactions implement a two-color list, a single unshifted variable, and the exclusion of two occupied cells. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotTransfer

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBoolean
open DiagonalSlotTransfer
set_option autoImplicit false
variable {R : Type*} [CommRing R]

/-- Only the two named colors survive the sum over the private color y. -/
def domain (R : Type*) [CommRing R] (f t s : Color) : R :=
  ∑ y : Color, kernel (-7:R) y f * kernel (-7) y t * kernel (-49) s y

private theorem integer_domain : ∀ f t s : Color, f≠t →
    domain ℤ f t s = if s=f ∨ s=t then 7^4 else 0 := by decide

theorem domain_eq (f t s : Color) (h : f≠t) :
    domain R f t s = if s=f ∨ s=t then 7^4 else 0 := by
  have mapped := congrArg (Int.castRingHom R) (integer_domain f t s h)
  have castK (z : ℤ) (a b : Color) :
      (Int.castRingHom R) (kernel z a b)=kernel (z:R) a b := by
    by_cases e : a=b <;> simp [kernel,e]
  unfold domain at mapped ⊢
  simp only [map_sum,map_mul,castK] at mapped
  split_ifs at mapped ⊢ with e <;> norm_num at mapped ⊢ <;> exact mapped

theorem restrict_sum (f t : Color) (h : f≠t) (w : Color → R) :
    (∑ s, domain R f t s*w s)=7^4*(w f+w t) := by
  have term (s : Color) : domain R f t s*w s =
      (if s=f then 7^4*w f else 0)+(if s=t then 7^4*w t else 0) := by
    rw [domain_eq _ _ _ h]
    by_cases a : s=f <;> by_cases b : s=t <;> simp_all
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [mul_add]

def state (b : Bool) : Color := if b then 4 else 1

/-- The variable z is used literally on one edge. All auxiliary labels are integers. -/
def unary (z : R) (s : Color) : R :=
  ∑ y : Color, domain R 1 7 y *
    (kernel (-7) s y * kernel (-14) y 7 * kernel z y 1 * kernel (-8) s 1)

theorem unary_eq (z : R) (b : Bool) :
    unary z (state b)=7^7*(if b then z else 1) := by
  rw [unary,restrict_sum _ _ (by decide)]
  cases b <;> norm_num [kernel,state]
  ring

/-- The private color may equal the false color precisely when both inputs are true. -/
def exclusion (R : Type*) [CommRing R] (s t : Color) : R :=
  ∑ y : Color, domain R 1 7 y *
    (kernel (-7) s y * kernel (-7) t y * kernel (-14) y 1)

theorem exclusion_eq (b c : Bool) : exclusion R (state b) (state c)=
    if b && c then 0 else 7^7 := by
  rw [exclusion,restrict_sum _ _ (by decide)]
  cases b <;> cases c <;> norm_num [kernel,state]

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBoolean
