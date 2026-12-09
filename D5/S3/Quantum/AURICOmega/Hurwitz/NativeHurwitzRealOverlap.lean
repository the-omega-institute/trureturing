/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: The signed overlap of a bilateral unit-quaternion action fills the exact interval of imaginary projections. -/

import D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity
import Mathlib.Tactic

open scoped Quaternion RealInnerProductSpace InnerProductSpace
open D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzRealOverlap

private theorem real_mul_swap (u v : ℍ[ℝ]) : (u*v).re = (v*u).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem unit_normSq (a : unitary ℍ[ℝ]) : Quaternion.normSq (a : ℍ[ℝ]) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, CStarRing.norm_coe_unitary, mul_one]

private def asUnit (a : ℍ[ℝ]) (h : Quaternion.normSq a = 1) : unitary ℍ[ℝ] :=
  ⟨a, Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, h, Quaternion.coe_one],
    by rw [Quaternion.self_mul_star, h, Quaternion.coe_one]⟩⟩

private theorem im_norm (a : unitary ℍ[ℝ]) :
    ‖(a : ℍ[ℝ]).im‖ = Real.sqrt (1 - (a : ℍ[ℝ]).re^2) := by
  let b : ℍ[ℝ] := a
  have h : Quaternion.normSq b = 1 := unit_normSq a
  have sq := real_inner_self_eq_norm_sq b.im
  rw [Quaternion.inner_self] at sq
  simp [Quaternion.normSq_def'] at h sq
  rw [← Real.sqrt_sq (norm_nonneg b.im)]
  congr 1
  change ‖b.im‖^2 = 1-b.re^2
  linarith

private theorem split_inner (a b : ℍ[ℝ]) :
    (a*star b).re = a.re*b.re + ⟪a.im,b.im⟫_ℝ := by
  simp [Quaternion.inner_def]
  ring

private theorem exists_pure_unit_perp (v : ℍ[ℝ]) :
    ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ = 1 ∧ ⟪w,v⟫_ℝ = 0 := by
  let r : ℍ[ℝ] := ⟨0,-v.imJ,v.imI,0⟩
  have perp : ⟪r,v⟫_ℝ = 0 := by
    simp [r, Quaternion.inner_def]
    ring
  by_cases nonzero : r = 0
  · have vi : v.imI = 0 := by
      simpa [r] using congrArg (fun x : ℍ[ℝ] => x.imJ) nonzero
    let w : ℍ[ℝ] := ⟨0,1,0,0⟩
    have norm : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def']
      norm_num [w]
    refine ⟨w,rfl, ?_, ?_⟩
    · nlinarith [norm_nonneg w]
    · simp [w, Quaternion.inner_def, vi]
  · let w := ‖r‖⁻¹ • r
    refine ⟨w, ?_, ?_, ?_⟩
    · simp [w,r]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)
    · rw [real_inner_smul_left, perp, mul_zero]

/-- At a fixed scalar coordinate and norm, the imaginary component realizes the entire
interval of inner products against any fixed imaginary vector. -/
private theorem exists_with_inner (a : unitary ℍ[ℝ]) (v : ℍ[ℝ]) (vp : v.re = 0)
    (d : ℝ) (bound : |d| ≤ ‖(a : ℍ[ℝ]).im‖*‖v‖) :
    ∃ b : unitary ℍ[ℝ], (b : ℍ[ℝ]).re = (a : ℍ[ℝ]).re ∧ ⟪(b : ℍ[ℝ]).im,v⟫_ℝ = d := by
  by_cases zero : v = 0
  · rw [zero, norm_zero, mul_zero, abs_le] at bound
    refine ⟨a,rfl,?_⟩
    rw [zero, inner_zero_right]
    linarith [bound.1,bound.2]
  let s := ‖(a : ℍ[ℝ]).im‖
  have pos : 0 < ‖v‖ := norm_pos_iff.mpr zero
  let e := ‖v‖⁻¹ • v
  have er : e.re = 0 := by simp [e, vp]
  have en : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  obtain ⟨w,wr,wn,wv⟩ := exists_pure_unit_perp v
  have ew : ⟪e,w⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_smul_right, wv, mul_zero]
  let c := d/‖v‖
  have cab : |c| ≤ s := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact bound
  have ss : c^2 ≤ s^2 := by
    rwa [← sq_abs c, sq_le_sq₀ (abs_nonneg c) (norm_nonneg _)]
  let k := Real.sqrt (s^2-c^2)
  have ks : k^2 = s^2-c^2 := Real.sq_sqrt (sub_nonneg.mpr ss)
  let q := c • e + k • w
  have qr : q.re = 0 := by simp [q,er,wr]
  have qs : Quaternion.normSq q = s^2 := by
    have ee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, en, one_pow]
    have ww : ⟪w,w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, wn, one_pow]
    have we : ⟪w,e⟫_ℝ = 0 := by rw [real_inner_comm,ew]
    rw [← Quaternion.inner_self]
    simp only [q, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ee, ww, ew, we, mul_zero]
    nlinarith
  have qv : ⟪q,v⟫_ℝ = d := by
    simp only [q, e, inner_add_left, real_inner_smul_left, wv, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, c]
    field_simp
  let b : ℍ[ℝ] := ⟨(a : ℍ[ℝ]).re, q.imI,q.imJ,q.imK⟩
  have bi : b.im = q := by ext <;> simp [b,qr]
  have bn : Quaternion.normSq b = 1 := by
    have sa := im_norm a
    have sq : s^2 = 1 - (a : ℍ[ℝ]).re^2 := by
      change ‖(a : ℍ[ℝ]).im‖^2 = _
      rw [sa, Real.sq_sqrt]
      have h := unit_normSq a
      simp [Quaternion.normSq_def'] at h
      nlinarith [sq_nonneg (a : ℍ[ℝ]).imI,sq_nonneg (a : ℍ[ℝ]).imJ,sq_nonneg (a : ℍ[ℝ]).imK]
    simp [Quaternion.normSq_def',qr] at qs
    simp [b,Quaternion.normSq_def']
    linarith
  exact ⟨asUnit b bn,rfl,by simpa only [show (asUnit b bn : ℍ[ℝ]) = b from rfl,bi] using qv⟩

/-- The signed overlap of a real bilateral unit-quaternion action is the closed interval
centered at the product of the real parts and with radius the product of imaginary norms. -/
theorem signed_overlap_interval (u v : unitary ℍ[ℝ]) :
    Set.range (fun x : unitary ℍ[ℝ] => (star (x : ℍ[ℝ]) * (u : ℍ[ℝ]) * x * star (v : ℍ[ℝ])).re) =
      let center := (u : ℍ[ℝ]).re*(v : ℍ[ℝ]).re
      let radius := Real.sqrt (1-(u : ℍ[ℝ]).re^2)*(Real.sqrt (1-(v : ℍ[ℝ]).re^2))
      Set.Icc (center-radius) (center+radius) := by
  let center := (u : ℍ[ℝ]).re*(v : ℍ[ℝ]).re
  let radius := ‖(u : ℍ[ℝ]).im‖ * ‖(v : ℍ[ℝ]).im‖
  change _ = Set.Icc (center-_) (center+_)
  rw [← im_norm u, ← im_norm v]
  change _ = Set.Icc (center-radius) (center+radius)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let a : unitary ℍ[ℝ] := star x * u * x
    have aRe : (a : ℍ[ℝ]).re = (u : ℍ[ℝ]).re := by
      change (star (x : ℍ[ℝ]) * (u : ℍ[ℝ]) * x).re = _
      rw [real_mul_swap (star (x : ℍ[ℝ]) * (u : ℍ[ℝ])) (x : ℍ[ℝ]),
        ← mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self x, one_mul]
    have scale : ‖(a : ℍ[ℝ]).im‖ = ‖(u : ℍ[ℝ]).im‖ := by rw [im_norm,im_norm,aRe]
    have bound := abs_real_inner_le_norm (a : ℍ[ℝ]).im (v : ℍ[ℝ]).im
    rw [scale, abs_le] at bound
    change center-radius ≤ ((a : ℍ[ℝ])*star (v : ℍ[ℝ])).re ∧
      ((a : ℍ[ℝ])*star (v : ℍ[ℝ])).re ≤ center+radius
    rw [split_inner, aRe]
    have c : center = (u : ℍ[ℝ]).re*(v : ℍ[ℝ]).re := rfl
    constructor <;> linarith [bound.1,bound.2]
  · intro range
    have bound : |y-center| ≤ radius := by
      change center-radius ≤ y ∧ y ≤ center+radius at range
      rw [abs_le]
      constructor <;> linarith [range.1,range.2]
    obtain ⟨a,are,av⟩ := exists_with_inner u (v : ℍ[ℝ]).im (by simp) (y-center) bound
    obtain ⟨c, conjugate⟩ := exists_unitary_mul_eq_mul u a are.symm
    refine ⟨star c, ?_⟩
    have move : c * u * star c = a := by
      rw [conjugate, mul_assoc, Unitary.mul_star_self, mul_one]
    change (star ((star c : unitary ℍ[ℝ]) : ℍ[ℝ]) * (u : ℍ[ℝ]) *
      ((star c : unitary ℍ[ℝ]) : ℍ[ℝ]) * star (v : ℍ[ℝ])).re = y
    rw [Unitary.coe_star, star_star, ← Submonoid.coe_mul, ← Unitary.coe_star,
      ← Submonoid.coe_mul, move, split_inner, are, av]
    have h : center = (u : ℍ[ℝ]).re*(v : ℍ[ℝ]).re := rfl
    linarith

end D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzRealOverlap
