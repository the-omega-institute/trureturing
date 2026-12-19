/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation
   mirror-E: none(waiver:finite-cap-moment-law)
   anchors: []
   utility: none
   digest: Sharp conditional two-survivor and field-box moment bounds. -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace TwoCapConditionalAssociation
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- On conditioning only zeros, the least favorable singleton test is attained
with exactly two sites remaining. Conditioning a one leaves no joint occupancy. -/
theorem two_survivor_controls_zero_conditionings (K C μ M : F)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hM : 0 ≤ M) :
    (∀ r : F, 2 ≤ r → (K-C*(r-2)*μ/2)*M ≤ C^2*μ^2) ↔ K*M ≤ C^2*μ^2 := by
  constructor
  · intro h
    simpa using h 2 le_rfl
  · intro h r hr
    have hn : 0 ≤ C*(r-2)*μ/2 :=
      div_nonneg (mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hr)) hμ) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (sub_le_self K hn) hM).trans h

/-- Exact field-box second-moment ratio bound, after cancelling all
normalization factors. -/
theorem box_moment_ratio (l h μ M : F) (hl : 0 < l) (hlh : l ≤ h)
    (hm : M ≤ (l+h)*μ-l*h) :
    4*l*h*M ≤ (l+h)^2*μ^2 := by
  have hh : 0 < h := hl.trans_le hlh
  have hp : 0 ≤ 4*l*h := mul_nonneg (mul_nonneg (by norm_num) hl.le) hh.le
  have hprod := mul_le_mul_of_nonneg_left hm hp
  nlinarith only [hprod, sq_nonneg ((l+h)*μ-2*l*h)]

/-- The extremizer has a particularly simple exact tilted high-field weight. -/
theorem endpoint_ratio_optimizer (l h : F) (hl : 0 < l) (hlh : l ≤ h) :
    let a := l/(l+h)
    let μ := (1-a)*l+a*h
    let M := (1-a)*l^2+a*h^2
    0 < μ ∧ M = l*h ∧ 4*l*h*M = (l+h)^2*μ^2 := by
  have hh : 0 < h := hl.trans_le hlh
  have hd : 0 < l+h := add_pos hl hh
  dsimp only
  have he : (1-l/(l+h))*l+(l/(l+h))*h = 2*l*h/(l+h) := by
    field_simp [hd.ne']
    ring
  have hm : (1-l/(l+h))*l^2+(l/(l+h))*h^2 = l*h := by
    field_simp [hd.ne']
    ring
  rw [he,hm]
  refine ⟨div_pos (mul_pos (mul_pos (by norm_num) hl) hh) hd, rfl, ?_⟩
  field_simp [hd.ne']
  ring

theorem uniform_box_cna_sign_iff (K C l h : F) (hK : 0 ≤ K)
    (hl : 0 < l) (hlh : l ≤ h) :
    (∀ μ M : F, M ≤ (l+h)*μ-l*h → K*M ≤ C^2*μ^2) ↔
      K*(l+h)^2 ≤ 4*C^2*l*h := by
  have hh : 0 < h := hl.trans_le hlh
  have hd : 0 < l+h := add_pos hl hh
  have hp : 0 < 4*l*h := mul_pos (mul_pos (by norm_num) hl) hh
  constructor
  · intro H
    let a := l/(l+h)
    let μ := (1-a)*l+a*h
    let M := (1-a)*l^2+a*h^2
    obtain ⟨_, hM, hRatio⟩ := endpoint_ratio_optimizer l h hl hlh
    change M = l*h at hM
    change 4*l*h*M = (l+h)^2*μ^2 at hRatio
    have he : (l+h)*μ = 2*l*h := by
      dsimp [μ,a]
      field_simp [hd.ne']
      ring
    have hc : l*h ≤ (l+h)*μ-l*h := by rw [he]; linarith
    have hi := mul_le_mul_of_nonneg_right (H μ (l*h) hc) (sq_nonneg (l+h))
    have hs : (l+h)^2*μ^2=(2*l*h)^2 := by
      rw [← hRatio,hM]
      ring
    apply le_of_mul_le_mul_right _ (mul_pos hl hh)
    calc
      (K*(l+h)^2)*(l*h) = (K*(l*h))*(l+h)^2 := by ring
      _ ≤ C^2*μ^2*(l+h)^2 := hi
      _ = (4*C^2*l*h)*(l*h) := by
        rw [mul_assoc,mul_comm (μ^2) ((l+h)^2),hs]
        ring
  · intro H μ M hM
    have hs := mul_le_mul_of_nonneg_left (box_moment_ratio l h μ M hl hlh hM) hK
    have ht := mul_le_mul_of_nonneg_right H (sq_nonneg μ)
    apply le_of_mul_le_mul_left _ hp
    calc
      (4*l*h)*(K*M) = K*(4*l*h*M) := by ring
      _ ≤ K*((l+h)^2*μ^2) := hs
      _ = (K*(l+h)^2)*μ^2 := by ring
      _ ≤ (4*C^2*l*h)*μ^2 := ht
      _ = (4*l*h)*(C^2*μ^2) := by ring

#print axioms uniform_box_cna_sign_iff
#print axioms two_survivor_controls_zero_conditionings
#print axioms box_moment_ratio
#print axioms endpoint_ratio_optimizer
end TwoCapConditionalAssociation
