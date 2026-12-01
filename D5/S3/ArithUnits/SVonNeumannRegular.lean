/- GID: D5/S3/ArithUnits/SVonNeumannRegular
   generality: G
   mirror-B: D5/B/S3/ArithUnits/SVonNeumannRegular
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Test additive closure of relative regular elements using two relative units. -/

import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bennis–Bouziri–Kumar–Singh, Problem 2.9

Definition 2.1 of [arXiv:2603.18890v1](https://arxiv.org/abs/2603.18890v1)
defines relative invertibility and von Neumann regularity. Problem 2.9 asks
when the regular elements form a subring. Testing sums of two relative units
is sufficient over any commutative unital ring.
-/

namespace D5.S3.ArithUnits.SVonNeumannRegular

variable {R : Type*} [CommRing R]

/-- `a` is S-invertible if a multiple of `a` belongs to `S`. -/
def SUnit (S : Submonoid R) (a : R) : Prop :=
  ∃ b : R, a * b ∈ S

/-- `a` is S-von Neumann regular if `s * a = a ^ 2 * x` for some `s ∈ S` and `x`. -/
def SVNR (S : Submonoid R) (a : R) : Prop :=
  ∃ s : R, s ∈ S ∧ ∃ x : R, s * a = a ^ 2 * x

private theorem svnr_zero (S : Submonoid R) : SVNR S (0 : R) := by
  exact ⟨1, S.one_mem, 0, by simp⟩

private theorem svnr_one (S : Submonoid R) : SVNR S (1 : R) := by
  exact ⟨1, S.one_mem, 1, by simp⟩

private theorem svnr_neg {S : Submonoid R} {a : R} (ha : SVNR S a) : SVNR S (-a) := by
  rcases ha with ⟨s, hs, x, hx⟩
  refine ⟨s, hs, -x, ?_⟩
  linear_combination -hx

private theorem svnr_mul {S : Submonoid R} {a b : R} (ha : SVNR S a) (hb : SVNR S b) :
    SVNR S (a * b) := by
  rcases ha with ⟨s, hs, x, hx⟩
  rcases hb with ⟨t, ht, y, hy⟩
  refine ⟨s * t, S.mul_mem hs ht, x * y, ?_⟩
  calc
    (s * t) * (a * b) = (s * a) * (t * b) := by ring
    _ = (a ^ 2 * x) * (b ^ 2 * y) := by rw [hx, hy]
    _ = (a * b) ^ 2 * (x * y) := by ring

private theorem sunit_svnr {S : Submonoid R} {a : R} (ha : SUnit S a) : SVNR S a := by
  rcases ha with ⟨b, hb⟩
  exact ⟨a * b, hb, b, by ring⟩

/-- The two factors obtained by adding the complementary part `d - e` multiply to `d²`. -/
private theorem completion_mul {a d p e : R} (hep : a * p = e)
    (he : e ^ 2 = d * e) (hea : e * a = d * a) :
    (a + d - e) * (e * p + d - e) = d ^ 2 := by
  calc
    (a + d - e) * (e * p + d - e) =
        e * (a * p) + a * (d - e) + (d - e) * e * p + (d - e) ^ 2 := by ring
    _ = d ^ 2 := by
      rw [hep]
      linear_combination (2 - p) * he - hea

/-- If multiplication by `E` makes `X` and `Y` equal, it also equates their squares. -/
private theorem mul_sq_eq_of_mul_eq {E X Y : R} (h : E * X = E * Y) :
    E * X ^ 2 = E * Y ^ 2 := by
  linear_combination (X + Y) * h

/-- The two-S-invertible-element criterion for additive closure. -/
theorem svnr_add_iff_sunit_pair (S : Submonoid R) :
    (∀ a b : R, SVNR S a → SVNR S b → SVNR S (a + b)) ↔
      (∀ u v : R, SUnit S u → SUnit S v → SVNR S (u + v)) := by
  constructor
  · intro h u v hu hv
    exact h u v (sunit_svnr hu) (sunit_svnr hv)
  · intro h a b ha hb
    -- Put the two witnesses over the common multiplier d.
    rcases ha with ⟨s, hs, x, hx⟩
    rcases hb with ⟨t, ht, y, hy⟩
    let d := s * t
    let p := t * x
    let q := s * y
    have hd : d ∈ S := S.mul_mem hs ht
    have hda : d * a = a ^ 2 * p := by
      dsimp [d, p]
      linear_combination t * hx
    have hdb : d * b = b ^ 2 * q := by
      dsimp [d, q]
      linear_combination s * hy
    let e := a * p
    let f := b * q
    have he : e ^ 2 = d * e := by
      dsimp only [e]
      linear_combination -p * hda
    have hea : e * a = d * a := by
      dsimp only [e]
      linear_combination -hda
    have hf : f ^ 2 = d * f := by
      dsimp only [f]
      linear_combination -q * hdb
    have hfb : f * b = d * b := by
      dsimp only [f]
      linear_combination -hdb
    -- Manufacture two S-invertible elements and apply the hypothesis to their sum.
    let v := a + d - e
    let w := e * p + d - e
    let z := b + d - f
    let l := f * q + d - f
    have hvw : v * w = d ^ 2 := completion_mul rfl he hea
    have hzl : z * l = d ^ 2 := completion_mul rfl hf hfb
    have hv : SUnit S v := ⟨w, hvw ▸ S.pow_mem hd 2⟩
    have hz : SUnit S z := ⟨l, hzl ▸ S.pow_mem hd 2⟩
    obtain ⟨r, hr, k, hk⟩ := h v z hv hz
    -- Isolate the three contributions to X = a + b.
    let X := a + b
    let P := e * (d - f)
    let Q := (d - e) * f
    let T := e * f
    have hPX : P * X = P * v := by
      dsimp only [P, X, v]
      linear_combination (d - f) * he - e * hfb
    have hQX : Q * X = Q * z := by
      dsimp only [Q, X, z]
      linear_combination (d - e) * hf - f * hea
    have hTX : T * X = T * (v + z) := by
      dsimp only [T, X, v, z]
      linear_combination f * he + e * hf
    have hsum : (P + Q + T) * X = d ^ 2 * X := by
      dsimp only [P, Q, T, X]
      linear_combination (d - f) * hea + (d - e) * hfb
    have hPpow : X ^ 2 * P * w = d ^ 2 * P * X := by
      calc
        X ^ 2 * P * w = (P * X ^ 2) * w := by ring
        _ = (P * v ^ 2) * w := by rw [mul_sq_eq_of_mul_eq hPX]
        _ = (P * v) * (v * w) := by ring
        _ = d ^ 2 * P * X := by rw [hvw, ← hPX]; ring
    have hQpow : X ^ 2 * Q * l = d ^ 2 * Q * X := by
      calc
        X ^ 2 * Q * l = (Q * X ^ 2) * l := by ring
        _ = (Q * z ^ 2) * l := by rw [mul_sq_eq_of_mul_eq hQX]
        _ = (Q * z) * (z * l) := by ring
        _ = d ^ 2 * Q * X := by rw [hzl, ← hQX]; ring
    have hTpow : X ^ 2 * T * k = r * T * X := by
      calc
        X ^ 2 * T * k = (T * X ^ 2) * k := by ring
        _ = (T * (v + z) ^ 2) * k := by rw [mul_sq_eq_of_mul_eq hTX]
        _ = T * ((v + z) ^ 2 * k) := by ring
        _ = T * (r * (v + z)) := by rw [hk]
        _ = r * (T * (v + z)) := by ring
        _ = r * T * X := by rw [← hTX]; ring
    -- Assemble the coefficient and the multiplier d⁴r ∈ S.
    let c := r * (P * w + Q * l) + d ^ 2 * T * k
    refine ⟨d ^ 4 * r, S.mul_mem (S.pow_mem hd 4) hr, c, ?_⟩
    change (d ^ 4 * r) * X = X ^ 2 * c
    symm
    calc
      X ^ 2 * c = r * (X ^ 2 * P * w + X ^ 2 * Q * l) + d ^ 2 * (X ^ 2 * T * k) := by
        dsimp only [c]
        ring
      _ = r * d ^ 2 * ((P + Q + T) * X) := by rw [hPpow, hQpow, hTpow]; ring
      _ = (d ^ 4 * r) * X := by rw [hsum]; ring

/-- Problem 2.9 in the paper's equivalent subring formulation. -/
theorem svnr_subring_iff_sunit_pair (S : Submonoid R) :
    (∃ A : Subring R, (A : Set R) = {a | SVNR S a}) ↔
      (∀ u v : R, SUnit S u → SUnit S v → SVNR S (u + v)) := by
  rw [← svnr_add_iff_sunit_pair]
  constructor
  · rintro ⟨A, hA⟩ a b ha hb
    change a ∈ {x | SVNR S x} at ha
    change b ∈ {x | SVNR S x} at hb
    change a + b ∈ {x | SVNR S x}
    rw [← hA] at ha hb ⊢
    exact A.add_mem ha hb
  · intro hadd
    exact ⟨{ carrier := {a | SVNR S a}
             zero_mem' := svnr_zero S
             one_mem' := svnr_one S
             add_mem' := fun ha hb => hadd _ _ ha hb
             neg_mem' := svnr_neg
             mul_mem' := svnr_mul }, rfl⟩

end D5.S3.ArithUnits.SVonNeumannRegular
