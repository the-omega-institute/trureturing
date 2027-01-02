/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/EqualKernelZeroNoGo
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/EqualKernelZeroNoGo
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Scalar-zero equal-kernel local obstruction through exact projection norm and signed circulant determinant. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.ZeroPairLiteralAggregate

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.EqualKernelZeroNoGo
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
open D5.S3.Quantum.Measurement.HigherUnbiased.LiteralWeightedMidpoint
open D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum
open D5.S3.Quantum.Measurement.HigherUnbiased.ZeroPairLiteralAggregate

/-- Exact norm identity for the three projected coordinates in the scalar-zero case. -/
theorem zero_projection_norm_identity (a b c : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (((b*c/a-a*c/b-a*b/c)^2+(a*c/b-a*b/c-b*c/a)^2+(a*b/c-b*c/a-a*c/b)^2)-
        (a^2+b^2+c^2))*(a*b*c)^2 =
      (3/2:ℝ)*((a^2*b^2-a^2*c^2)^2+(a^2*b^2-b^2*c^2)^2+(a^2*c^2-b^2*c^2)^2) := by
  field_simp [ha,hb,hc]
  ring

theorem zero_projection_uniform (a b c l1 l2 l3 : ℝ)
    (hn : a^2+b^2+c^2=1) (hl : l1^2+l2^2+l3^2=1)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (h1 : l2+l3+2*b*c/a=0) (h2 : l1+l3+2*a*c/b=0) (h3 : l1+l2+2*a*b/c=0) :
    a^2=1/3 ∧ b^2=1/3 ∧ c^2=1/3 := by
  have hl1 : l1=b*c/a-a*c/b-a*b/c := by linear_combination (h2+h3-h1)/2
  have hl2 : l2=a*c/b-a*b/c-b*c/a := by linear_combination (h1+h3-h2)/2
  have hl3 : l3=a*b/c-b*c/a-a*c/b := by linear_combination (h1+h2-h3)/2
  have hh := zero_projection_norm_identity a b c ha hb hc
  rw [←hl1,←hl2,←hl3,hl,hn] at hh
  have hab : (a^2*b^2-a^2*c^2)=0 := by
    have hsq : (a^2*b^2-a^2*c^2)^2=0 := by
      apply le_antisymm _ (sq_nonneg _)
      nlinarith [sq_nonneg (a^2*b^2-b^2*c^2),sq_nonneg (a^2*c^2-b^2*c^2)]
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hsq)
  have hac : (a^2*c^2-b^2*c^2)=0 := by
    have hsq : (a^2*c^2-b^2*c^2)^2=0 := by
      apply le_antisymm _ (sq_nonneg _)
      nlinarith [sq_nonneg (a^2*b^2-a^2*c^2),sq_nonneg (a^2*b^2-b^2*c^2)]
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hsq)
  have hbc : b^2=c^2 := by
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) (sub_eq_zero.mp hab)
  have hab2 : a^2=b^2 := by
    exact mul_right_cancel₀ (pow_ne_zero 2 hc) (sub_eq_zero.mp hac)
  constructor
  · linarith
  constructor <;> linarith

/-- A three-by-three real matrix with equal row/column sums and the midpoint complementary-pair identities has a circulant form. -/
theorem row_col_circulant (M : Matrix (Fin 3) (Fin 3) ℝ) (d : ℝ)
    (hr : ∀ i, ∑ j,M i j=d) (hc : ∀ j, ∑ i,M i j=d)
    (h01 : M 0 0+M 1 1=M 0 1+M 1 0)
    (h02 : M 0 0+M 2 2=M 0 2+M 2 0)
    (h12 : M 1 1+M 2 2=M 1 2+M 2 1) :
    M = !![d/3,M 0 1,M 0 2; M 0 2,d/3,M 0 1; M 0 1,M 0 2,d/3] := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  simp [Fin.sum_univ_succ] at hr0 hr1 hr2 hc0 hc1 hc2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem circulant_det_sign (M : Matrix (Fin 3) (Fin 3) ℝ) (d : ℝ)
    (hr : ∀ i, ∑ j,M i j=d) (hc : ∀ j, ∑ i,M i j=d)
    (h01 : M 0 0+M 1 1=M 0 1+M 1 0)
    (h02 : M 0 0+M 2 2=M 0 2+M 2 0)
    (h12 : M 1 1+M 2 2=M 1 2+M 2 1) :
    ∃ s : ℝ, 0≤s ∧ M.det=d*s := by
  let x := M 0 1; let y := M 0 2
  have he : M=!![d/3,x,y;y,d/3,x;x,y,d/3] := row_col_circulant M d hr hc h01 h02 h12
  have hsum : d/3+x+y=d := by
    have hh := hr 0
    rw [he] at hh
    simpa [Fin.sum_univ_succ,add_assoc] using hh
  let s := ((d/3-x)^2+(d/3-y)^2+(x-y)^2)/2
  refine ⟨s,by dsimp [s]; positivity,?_⟩
  rw [he,Matrix.det_fin_three]
  simp
  dsimp [s]
  linear_combination (((d/3)^2+x^2+y^2-(d/3)*x-(d/3)*y-x*y))*hsum

/-- Scalar-zero literal equal-kernel contradiction. -/
theorem equal_kernel_zero_midpoint_no_go (a b c : ℝ) (hn : a^2+b^2+c^2=1) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (he : SixFrameEqualities 1 1 1 (leftFrame a b c 0 1) (rightFrame a b c 0 1) (qRotation q)) : False := by
  let R := qRotation q
  let l := axisProjection a b c R
  have hR := qRotation_right_orthogonal q hq
  have hl : l 0^2+l 1^2+l 2^2=1 := axisProjection_norm a b c R hn hR
  obtain ⟨h1,h2,h3⟩ := zero_midpoint_literal a b c 1 1 1 R hn ha hb hc he
  simp only [one_mul,mul_one] at h1 h2 h3
  have hu := zero_projection_uniform a b c (l 0) (l 1) (l 2) hn hl ha hb hc h1 h2 h3
  obtain ⟨ha2,hb2,hc2⟩ := hu
  let P := a*b*c
  let d := -3*P
  have hP : P≠0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hd : d≠0 := by dsimp [d]; positivity
  have hP2 : P^2=1/27 := by dsimp [P]; rw [mul_pow,mul_pow,ha2,hb2,hc2]; norm_num
  have hA : b*c/a=3*P := by dsimp [P]; field_simp [ha]; nlinarith [congrArg (fun x:ℝ=>b*c*x) ha2]
  have hB : a*c/b=3*P := by dsimp [P]; field_simp [hb]; nlinarith [congrArg (fun x:ℝ=>a*c*x) hb2]
  have hC : a*b/c=3*P := by dsimp [P]; field_simp [hc]; nlinarith [congrArg (fun x:ℝ=>a*b*x) hc2]
  rw [show 2*b*c/a=2*(b*c/a) by ring,hA] at h1
  rw [show 2*a*c/b=2*(a*c/b) by ring,hB] at h2
  rw [show 2*a*b/c=2*(a*b/c) by ring,hC] at h3
  have hl0 : l 0=d := by dsimp [d,l] at *; linarith
  have hl1 : l 1=d := by dsimp [d,l] at *; linarith
  have hl2 : l 2=d := by dsimp [d,l] at *; linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ![a,b,c] i*R i j
  have hcol (j : Fin 3) : ∑ i,M i j=d := by
    fin_cases j
    · simpa [M,l,axisProjection,Fin.sum_univ_succ,add_assoc] using hl0
    · simpa [M,l,axisProjection,Fin.sum_univ_succ,add_assoc] using hl1
    · simpa [M,l,axisProjection,Fin.sum_univ_succ,add_assoc] using hl2
  have hR00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 0) hR
  have hR11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 1 1) hR
  have hR22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 2 2) hR
  have hR01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 1) hR
  have hR02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 0 2) hR
  have hR12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ=>M 1 2) hR
  -- Re-express the actual R in the inner-product identities without expanding q.
  change (R*Rᵀ) 0 0=(1:Matrix (Fin 3) (Fin 3) ℝ) 0 0 at hR00
  change (R*Rᵀ) 1 1=(1:Matrix (Fin 3) (Fin 3) ℝ) 1 1 at hR11
  change (R*Rᵀ) 2 2=(1:Matrix (Fin 3) (Fin 3) ℝ) 2 2 at hR22
  change (R*Rᵀ) 0 1=(1:Matrix (Fin 3) (Fin 3) ℝ) 0 1 at hR01
  change (R*Rᵀ) 0 2=(1:Matrix (Fin 3) (Fin 3) ℝ) 0 2 at hR02
  change (R*Rᵀ) 1 2=(1:Matrix (Fin 3) (Fin 3) ℝ) 1 2 at hR12
  simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] at hR00 hR11 hR22 hR01 hR02 hR12
  have hr0 : d*(R 0 0+R 0 1+R 0 2)=a := by
    have e0 := hl0; have e1 := hl1; have e2 := hl2
    dsimp [l,axisProjection] at e0 e1 e2
    linear_combination -(R 0 0*e0+R 0 1*e1+R 0 2*e2)+a*hR00+b*hR01+c*hR02
  have hr1 : d*(R 1 0+R 1 1+R 1 2)=b := by
    have e0 := hl0; have e1 := hl1; have e2 := hl2
    dsimp [l,axisProjection] at e0 e1 e2
    linear_combination -(R 1 0*e0+R 1 1*e1+R 1 2*e2)+a*hR01+b*hR11+c*hR12
  have hr2 : d*(R 2 0+R 2 1+R 2 2)=c := by
    have e0 := hl0; have e1 := hl1; have e2 := hl2
    dsimp [l,axisProjection] at e0 e1 e2
    linear_combination -(R 2 0*e0+R 2 1*e1+R 2 2*e2)+a*hR02+b*hR12+c*hR22
  have hd2 : d^2=1/3 := by dsimp [d]; nlinarith only [hP2]
  have hs0 : (∑ j,M 0 j)=a*(R 0 0+R 0 1+R 0 2) := by
    simp [M,Fin.sum_univ_succ]
    ring
  have hs1 : (∑ j,M 1 j)=b*(R 1 0+R 1 1+R 1 2) := by
    simp [M,Fin.sum_univ_succ]
    ring
  have hs2 : (∑ j,M 2 j)=c*(R 2 0+R 2 1+R 2 2) := by
    simp [M,Fin.sum_univ_succ]
    ring
  have hrow (i : Fin 3) : ∑ j,M i j=d := by
    fin_cases i
    · change (∑ j,M 0 j)=d
      rw [hs0]
      apply mul_left_cancel₀ hd
      linear_combination a*hr0+ha2-hd2
    · change (∑ j,M 1 j)=d
      rw [hs1]
      apply mul_left_cancel₀ hd
      linear_combination b*hr1+hb2-hd2
    · change (∑ j,M 2 j)=d
      rw [hs2]
      apply mul_left_cancel₀ hd
      linear_combination c*hr2+hc2-hd2
  have hf := midpoint_raw_F a b c 0 1 1 1 1 R one_ne_zero he
  have hf0 := congrFun hf 0; have hf1 := congrFun hf 1; have hf2 := congrFun hf 2
  simp [midF,midFrhs,rightWeighted,midCross,Fin.sum_univ_succ] at hf0 hf1 hf2
  have h01 : M 0 0+M 1 1=M 0 1+M 1 0 := by
    dsimp [M]
    linear_combination 3*a*b*hf2-3*a*(R 0 0-R 0 1)*hb2-3*b*(R 1 1-R 1 0)*ha2
  have h02 : M 0 0+M 2 2=M 0 2+M 2 0 := by
    dsimp [M]
    linear_combination 3*a*c*hf1-3*a*(R 0 0-R 0 2)*hc2-3*c*(R 2 2-R 2 0)*ha2
  have h12 : M 1 1+M 2 2=M 1 2+M 2 1 := by
    dsimp [M]
    linear_combination 3*b*c*hf0-3*b*(R 1 1-R 1 2)*hc2-3*c*(R 2 2-R 2 1)*hb2
  have hdet : M.det=P := by
    have h := qRotation_det_one q hq
    change R.det=1 at h
    rw [Matrix.det_fin_three] at h ⊢
    simp [M,P]
    linear_combination a*b*c*h
  obtain ⟨z,hz,hcirc⟩ := circulant_det_sign M d hrow hcol h01 h02 h12
  have hh : P=(-3*P)*z := hdet.symm.trans hcirc
  have hh2 : 1=-3*z := by
    apply mul_left_cancel₀ hP
    linear_combination hh
  linarith

end D5.S3.Quantum.Measurement.HigherUnbiased.EqualKernelZeroNoGo
