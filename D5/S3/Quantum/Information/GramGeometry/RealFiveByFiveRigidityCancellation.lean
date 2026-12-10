/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRigidityCancellation
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Pfaffian cancellation and annihilation of the borders of saturated skew blocks. -/

import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import D5.S3.StatisticalMechanics.BoseSelectionCubicTwoBathRefutation
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# Cancellation for bordered skew blocks

The bordered pencil has vanishing borders when all slices in a real two-plane
satisfy the saturated trace and annihilation identities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds (skew_trace_defect_lower)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

section BorderedCancellation

private abbrev V4 := Fin 4 → ℝ
private theorem self_nonneg (x : V4) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private theorem outer_psd (x : V4) : (vecMulVec x x).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star x

private theorem det_zero_of_ann (K : M4) (x : V4)
    (hx : x ≠ 0) (hann : K *ᵥ x = 0) : K.det = 0 := by
  by_contra hdet
  have hu : IsUnit K := K.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  exact hx (mulVec_injective_iff_isUnit.mpr hu (hann.trans (mulVec_zero K).symm))

private theorem slice_dichotomy (K : M4) (h k : V4) (q : ℝ) (hq : 0 ≤ q)
    (hs : Kᵀ = -K)
    (hsat : Kᵀ * K + vecMulVec h h + vecMulVec k k = q • 1)
    (hh : K *ᵥ h = 0) (hk : K *ᵥ k = 0) :
    (h = 0 ∧ k = 0) ∨
      (h ⬝ᵥ h = q ∧ k ⬝ᵥ k = q ∧ h ⬝ᵥ k = 0) := by
  have he (x : V4) (hx : K *ᵥ x = 0) :
      (h ⬝ᵥ x) • h + (k ⬝ᵥ x) • k = q • x := by
    have he := congrArg (fun M : M4 => M *ᵥ x) hsat
    simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add,
      vecMulVec_mulVec, smul_mulVec, one_mulVec, op_smul_eq_smul] using he
  have eh := congrArg (fun x : V4 => h ⬝ᵥ x) (he h hh)
  have ek := congrArg (fun x : V4 => k ⬝ᵥ x) (he k hk)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at eh ek
  rw [dotProduct_comm k h] at eh ek
  have bound (a c : ℝ) (ha : 0 ≤ a) (he : a * a + c * c = q * a) : a ≤ q := by
    by_contra! hab
    have hp := mul_pos (lt_of_le_of_lt hq hab) (sub_pos.mpr hab)
    nlinarith [sq_nonneg c]
  have bh := bound _ _ (self_nonneg h) eh
  have bk := bound (k ⬝ᵥ k) (h ⬝ᵥ k) (self_nonneg k) (by linarith only [ek])
  by_cases hq0 : q = 0
  · left
    exact ⟨dotProduct_self_eq_zero.mp (le_antisymm (hq0 ▸ bh) (self_nonneg h)),
      dotProduct_self_eq_zero.mp (le_antisymm (hq0 ▸ bk) (self_nonneg k))⟩
  by_cases hz : h = 0 ∧ k = 0
  · exact Or.inl hz
  right
  have hd : K.det = 0 := by
    by_cases hn : h = 0
    · exact det_zero_of_ann K k (fun hkn => hz ⟨hn,hkn⟩) hk
    · exact det_zero_of_ann K h hn hh
  let r := (Real.sqrt q)⁻¹
  have hr : r * r * q = 1 := by
    have hsq := Real.sq_sqrt hq
    have hn : Real.sqrt q ≠ 0 := by intro he; rw [he] at hsq; norm_num at hsq; exact hq0 hsq.symm
    dsimp [r]
    calc
      _ = (√q)⁻¹ * (√q)⁻¹ * (√q)^2 := by rw [hsq]
      _ = 1 := by field_simp
  have hsat' : Kᵀ * K + (vecMulVec h h + vecMulVec k k) = q • 1 := by
    rw [← add_assoc, hsat]
  have hScaled : (r • K)ᵀ * (r • K) + (r*r) • (vecMulVec h h + vecMulVec k k) = 1 := by
    rw [transpose_smul, smul_mul_smul, ← smul_add, hsat', smul_smul, hr, one_smul]
  have hps : ((1 : M4) - (r • K)ᵀ * (r • K)).PosSemidef := by
    rw [show (1 : M4) - (r • K)ᵀ * (r • K) = (r*r) • (vecMulVec h h + vecMulVec k k) by
      rw [← hScaled]; abel]
    exact ((outer_psd h).add (outer_psd k)).smul (mul_self_nonneg r)
  have hsk : (r • K)ᵀ = -(r • K) := by rw [transpose_smul, hs, smul_neg]
  have hdet : (r • K).det = 0 := by simp [hd]
  have hgap := (skew_trace_defect_lower (r • K) hps hsk).2
    (by norm_num : Even (Fintype.card (Fin 4))) hdet
  have ht := congrArg Matrix.trace hScaled
  simp only [trace_add, trace_smul, trace_vecMulVec, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul] at ht
  change 2 ≤ (Fintype.card (Fin 4) : ℝ) - ((r • K)ᵀ * (r • K)).trace at hgap
  rw [Fintype.card_fin] at hgap
  norm_num only [Nat.cast_ofNat] at hgap
  have hl : 2 ≤ r*r*(h ⬝ᵥ h + k ⬝ᵥ k) := by linarith only [ht,hgap]
  have hp := mul_le_mul_of_nonneg_left bh (mul_self_nonneg r)
  have hp' := mul_le_mul_of_nonneg_left bk (mul_self_nonneg r)
  have hrpos : 0 < r*r := by
    have hnn := mul_self_nonneg r
    by_contra! hle
    have hz : r*r = 0 := le_antisymm hle hnn
    rw [hz, zero_mul] at hr
    norm_num at hr
  have ha : h ⬝ᵥ h = q := by
    apply le_antisymm bh
    by_contra! hlt
    have hlt' := mul_lt_mul_of_pos_left hlt hrpos
    linarith only [hl, hp', hlt', hr]
  have hb : k ⬝ᵥ k = q := by
    apply le_antisymm bk
    by_contra! hlt
    have hlt' := mul_lt_mul_of_pos_left hlt hrpos
    linarith only [hl, hp, hlt', hr]
  exact ⟨ha, hb, by rw [ha] at eh; nlinarith only [eh]⟩

/-- The fixed upper-entry contraction, trilinear in K, h, k. -/
private noncomputable def phi (K : M4) (h k : V4) : ℝ :=
  K 0 1 * (h 2 * k 3 - h 3 * k 2) -
  K 0 2 * (h 1 * k 3 - h 3 * k 1) +
  K 0 3 * (h 1 * k 2 - h 2 * k 1) +
  K 1 2 * (h 0 * k 3 - h 3 * k 0) -
  K 1 3 * (h 0 * k 2 - h 2 * k 0) +
  K 2 3 * (h 0 * k 1 - h 1 * k 0)

open D5.S3.StatisticalMechanics.BoseSelectionCubicTwoBathRefutation (pfaffianVector)

/-- Read the existing signed Pfaffian vector in its final coordinate.
The arbitrary extension of the four-by-four block is irrelevant to this coordinate. -/
private noncomputable def pf4 (K : M4) : ℝ :=
  pfaffianVector (fun i j : Fin 5 =>
    K ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩) (Fin.last 4)

private theorem pf4_formula (K : M4) :
    pf4 K = K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2 := rfl

private theorem det_eq_pf4_sq (K : M4) (hs : Kᵀ = -K) :
    K.det = pf4 K ^ 2 := by
  rw [pf4_formula]
  have h (i j : Fin 4) : K j i = -K i j := congrFun (congrFun hs i) j
  have hd (i : Fin 4) : K i i = 0 := CharZero.eq_neg_self_iff.mp (h i i)
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ]
  simp only [hd, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

private theorem pf4_border (K : M4) (h k : V4) (a : ℝ) :
    pf4 (a • K + (vecMulVec h k - vecMulVec k h)) =
      a^2 * pf4 K + a * phi K h k := by
  simp only [pf4_formula, phi, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply]
  ring

private theorem mixed_square (K : M4) (h k : V4) (q : ℝ) (hq : 0 < q)
    (hs : Kᵀ = -K)
    (hsat : Kᵀ * K + vecMulVec h h + vecMulVec k k = q • 1)
    (hh : K *ᵥ h = 0) (hk : K *ᵥ k = 0)
    (ha : h ⬝ᵥ h = q) (hb : k ⬝ᵥ k = q) (hc : h ⬝ᵥ k = 0) :
    phi K h k ^ 2 = q ^ 3 := by
  have hd : K.det = 0 := det_zero_of_ann K h (by
    intro hz
    simp [hz] at ha
    linarith) hh
  have hp : pf4 K = 0 := by
    have hd' := det_eq_pf4_sq K hs
    rw [hd] at hd'
    nlinarith only [hd']
  let R := vecMulVec h k - vecMulVec k h
  let a := Real.sqrt q
  have ha2 : a*a = q := by simpa [a, pow_two] using Real.sq_sqrt hq.le
  have hR : Rᵀ = -R := by
    simp only [R, transpose_sub, transpose_vecMulVec]
    abel
  have hRmul : Rᵀ * R = q • (vecMulVec h h + vecMulVec k k) := by
    simp only [R, transpose_sub, transpose_vecMulVec, sub_mul, mul_sub,
      vecMulVec_mul_vecMulVec, ha, hb, hc, dotProduct_comm k h, zero_smul,
      vecMulVec_zero, vecMulVec_smul, sub_zero, zero_sub, sub_neg_eq_add, smul_add]
    abel
  have hKR : K * R = 0 := by
    simp [R, mul_sub, mul_vecMulVec, hh, hk]
  have hKtrR : Kᵀ * R = 0 := by rw [hs, neg_mul, hKR, neg_zero]
  have hRtrK : Rᵀ * K = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose hKtrR
  let M := a • K + R
  have hM : Mᵀ = -M := by simp [M, transpose_add, transpose_smul, hs, hR, smul_neg, add_comm]
  have hgram : Mᵀ * M = (q*q) • 1 := by
    simp only [M, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hKtrR, hRtrK, smul_zero, add_zero,
      zero_add, ha2, hRmul, ← smul_add]
    rw [← add_assoc, hsat, smul_smul]
  have hdet := congrArg Matrix.det hgram
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at hdet
  rw [det_eq_pf4_sq M hM] at hdet
  have hpf : pf4 M = a * phi K h k := by
    change pf4 (a • K + (vecMulVec h k - vecMulVec k h)) = _
    rw [pf4_border, hp, mul_zero, zero_add]
  rw [hpf] at hdet
  have hsq : (phi K h k ^ 2)^2 = (q^3)^2 := by
    have he : q^2 * ((phi K h k ^ 2)^2 - (q^3)^2) = 0 := by
      calc
        _ = (a * phi K h k)^2 * (a * phi K h k)^2 - (q*q)^4 := by
          rw [← ha2]
          ring
        _ = 0 := sub_eq_zero.mpr hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq.ne'))
  exact (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp hsq

/-- No real homogeneous cubic squares to the third power of the plane norm.
Only two axis and six affine evaluations are used. -/
private theorem cubic_impossible (a b c d : ℝ)
    (H : ∀ s t : ℝ, (a*s^3+b*s^2*t+c*s*t^2+d*t^3)^2 = (s*s+t*t)^3) :
    False := by
  have ha := H 1 0
  have hd := H 0 1
  norm_num at ha hd
  have he (t : ℝ) (ht : t ≠ 0) :
      a*b + (a*d+b*c)*t^2 + c*d*t^4 = 0 := by
    have hp := H 1 t
    have hm := H 1 (-t)
    have hmul : (4*t) * (a*b + (a*d+b*c)*t^2 + c*d*t^4) = 0 := by
      linear_combination hp - hm
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ht)
  have e1 := he 1 (by norm_num)
  have e2 := he 2 (by norm_num)
  have e3 := he 3 (by norm_num)
  norm_num at e1 e2 e3
  have hcd : c*d = 0 := by linear_combination (5*e1 - 8*e2 + 3*e3) / 120
  have hadbc : a*d+b*c = 0 := by linear_combination (e2-e1-15*hcd)/3
  have hab : a*b = 0 := by linear_combination e1 - hadbc - hcd
  have han : a ≠ 0 := by intro hz; norm_num [hz] at ha
  have hdn : d ≠ 0 := by intro hz; norm_num [hz] at hd
  have hb := (mul_eq_zero.mp hab).resolve_left han
  have hc := (mul_eq_zero.mp hcd).resolve_right hdn
  rw [hb, hc, zero_mul, add_zero] at hadbc
  exact (mul_ne_zero han hdn) hadbc


private theorem phi_expand (K₀ K₁ : M4) (h₀ h₁ k₀ k₁ : V4) (s t : ℝ) :
    phi (s • K₀ + t • K₁) (s • h₀ + t • h₁) (s • k₀ + t • k₁) =
      phi K₀ h₀ k₀ * s^3 +
      (phi K₁ h₀ k₀ + phi K₀ h₁ k₀ + phi K₀ h₀ k₁) * s^2*t +
      (phi K₀ h₁ k₁ + phi K₁ h₀ k₁ + phi K₁ h₁ k₀) * s*t^2 +
      phi K₁ h₁ k₁ * t^3 := by
  simp only [phi, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact saturated skew two-plane cancellation in coordinates. -/
private theorem pfaffian_cancellation_plane
    (K₀ K₁ : Matrix (Fin 4) (Fin 4) ℝ) (h₀ h₁ k₀ k₁ : Fin 4 → ℝ)
    (hs : ∀ s t : ℝ, (s • K₀ + t • K₁)ᵀ = -(s • K₀ + t • K₁))
    (hsat : ∀ s t : ℝ, (s • K₀ + t • K₁)ᵀ * (s • K₀ + t • K₁) +
      vecMulVec (s • h₀ + t • h₁) (s • h₀ + t • h₁) +
      vecMulVec (s • k₀ + t • k₁) (s • k₀ + t • k₁) = (s*s+t*t) • 1)
    (hh : ∀ s t : ℝ, (s • K₀ + t • K₁) *ᵥ (s • h₀ + t • h₁) = 0)
    (hk : ∀ s t : ℝ, (s • K₀ + t • K₁) *ᵥ (s • k₀ + t • k₁) = 0) :
    h₀ = 0 ∧ h₁ = 0 ∧ k₀ = 0 ∧ k₁ = 0 := by
  have dich (s t : ℝ) := slice_dichotomy (s • K₀ + t • K₁)
    (s • h₀ + t • h₁) (s • k₀ + t • k₁) (s*s+t*t)
    (add_nonneg (mul_self_nonneg s) (mul_self_nonneg t))
    (hs s t) (hsat s t) (hh s t) (hk s t)
  have d0 := dich 1 0
  have d1 := dich 0 1
  norm_num only [one_smul, zero_smul, zero_add, add_zero] at d0 d1
  have dplus := dich 1 1
  norm_num only [one_smul] at dplus
  rcases d0 with ⟨hh0,hk0⟩ | ⟨ha0,hb0,hc0⟩
  · rcases d1 with ⟨hh1,hk1⟩ | ⟨ha1,hb1,hc1⟩
    · exact ⟨hh0,hh1,hk0,hk1⟩
    · rw [hh0, zero_add, hk0, zero_add] at dplus
      rcases dplus with ⟨he,_⟩ | ⟨he,_,_⟩
      · simp [he] at ha1
      · linarith only [he,ha1]
  · rcases d1 with ⟨hh1,hk1⟩ | ⟨ha1,hb1,hc1⟩
    · rw [hh1, add_zero, hk1, add_zero] at dplus
      rcases dplus with ⟨he,_⟩ | ⟨he,_,_⟩
      · simp [he] at ha0
      · linarith only [he,ha0]
    · exfalso
      have dminus := dich 1 (-1)
      norm_num only [one_smul, neg_one_smul] at dminus
      have hplus : (h₀ + h₁) ⬝ᵥ (h₀ + h₁) ≤ 2 := by
        rcases dplus with ⟨he,_⟩ | ⟨he,_,_⟩
        · simp [he]
        · rw [he]
      have hminus : (h₀ + -h₁) ⬝ᵥ (h₀ + -h₁) ≤ 2 := by
        rcases dminus with ⟨he,_⟩ | ⟨he,_,_⟩
        · simp [he]
        · rw [he]
      simp only [add_dotProduct, dotProduct_add, dotProduct_neg, neg_dotProduct,
        dotProduct_comm h₁ h₀, ha0, ha1] at hplus hminus
      have hortho : h₀ ⬝ᵥ h₁ = 0 := by linarith only [hplus,hminus]
      have hn (s t : ℝ) :
          (s • h₀ + t • h₁) ⬝ᵥ (s • h₀ + t • h₁) = s*s+t*t := by
        simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, ha0, ha1, dotProduct_comm h₁ h₀, hortho, mul_zero, mul_one]
        ring
      apply cubic_impossible (phi K₀ h₀ k₀)
        (phi K₁ h₀ k₀ + phi K₀ h₁ k₀ + phi K₀ h₀ k₁)
        (phi K₀ h₁ k₁ + phi K₁ h₀ k₁ + phi K₁ h₁ k₀)
        (phi K₁ h₁ k₁)
      intro s t
      rw [← phi_expand]
      by_cases hq : s*s+t*t = 0
      · have hs0 : s = 0 := by nlinarith only [hq, sq_nonneg t]
        have ht0 : t = 0 := by nlinarith only [hq, sq_nonneg s]
        simp [hs0, ht0, phi]
      have hqpos : 0 < s*s+t*t :=
        lt_of_le_of_ne (add_nonneg (mul_self_nonneg s) (mul_self_nonneg t)) (Ne.symm hq)
      rcases dich s t with ⟨he,_⟩ | ⟨ha,hb,hc⟩
      · have hn' := hn s t
        rw [he, dotProduct_zero] at hn'
        linarith only [hn', hqpos]
      · exact mixed_square _ _ _ _ hqpos (hs s t) (hsat s t) (hh s t) (hk s t) ha hb hc

/-- Algebraic cancellation in the common orthonormal two-plane parameterization.
The four hypotheses are exactly the saturated skew and annihilation premises. -/
private theorem pfaffian_cancellation
    (K : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ)
    (h k : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hs : ∀ z, (K z)ᵀ = -K z)
    (hsat : ∀ z, (K z)ᵀ * K z + vecMulVec (h z) (h z) +
      vecMulVec (k z) (k z) = (z ⬝ᵥ z) • 1)
    (hh : ∀ z, K z *ᵥ h z = 0)
    (hk : ∀ z, K z *ᵥ k z = 0) :
    h = 0 ∧ k = 0 ∧ ∀ z, (K z)ᵀ * K z = (z ⬝ᵥ z) • 1 := by
  let e₀ : Fin 2 → ℝ := ![1,0]
  let e₁ : Fin 2 → ℝ := ![0,1]
  have hcoord (z : Fin 2 → ℝ) : z = z 0 • e₀ + z 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀,e₁]
  have hnorm (s t : ℝ) : (s • e₀ + t • e₁) ⬝ᵥ (s • e₀ + t • e₁) = s*s+t*t := by
    simp [dotProduct, Fin.sum_univ_two, e₀, e₁]
  obtain ⟨h0,h1,k0,k1⟩ := pfaffian_cancellation_plane (K e₀) (K e₁)
    (h e₀) (h e₁) (k e₀) (k e₁)
    (fun s t => by simpa only [map_add, map_smul] using hs (s • e₀ + t • e₁))
    (fun s t => by simpa only [map_add, map_smul, hnorm] using hsat (s • e₀ + t • e₁))
    (fun s t => by simpa only [map_add, map_smul] using hh (s • e₀ + t • e₁))
    (fun s t => by simpa only [map_add, map_smul] using hk (s • e₀ + t • e₁))
  have hz : h = 0 := by
    apply LinearMap.ext
    intro z
    have he := congrArg h (hcoord z)
    rw [map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero] at he
    simpa only [LinearMap.zero_apply] using he
  have kz : k = 0 := by
    apply LinearMap.ext
    intro z
    have he := congrArg k (hcoord z)
    rw [map_add, map_smul, map_smul, k0, k1, smul_zero, smul_zero, add_zero] at he
    simpa only [LinearMap.zero_apply] using he
  refine ⟨hz,kz,fun z => ?_⟩
  simpa [hz,kz] using hsat z

end BorderedCancellation

section RetainedBlock

private theorem border_dot_eq_zero_of_rank_one_corner {ι : Type*} [Fintype ι]
    (h c x : ι → ℝ) (R : Matrix ι Unit ℝ) (S : Matrix Unit Unit ℝ)
    (hQ : (fromBlocks (vecMulVec h h) R (replicateRow Unit c) S).PosSemidef)
    (hx : h ⬝ᵥ x = 0) : c ⬝ᵥ x = 0 := by
  let Q := fromBlocks (vecMulVec h h) R (replicateRow Unit c) S
  let z : ι ⊕ Unit → ℝ := Sum.elim x 0
  have hQz : Q *ᵥ z = Sum.elim (0 : ι → ℝ) (Function.const Unit (c ⬝ᵥ x)) := by
    change fromBlocks (vecMulVec h h) R (replicateRow Unit c) S *ᵥ z = _
    rw [fromBlocks_mulVec]
    change Sum.elim (vecMulVec h h *ᵥ x + R *ᵥ 0)
      (replicateRow Unit c *ᵥ x + S *ᵥ 0) = _
    simp [vecMulVec_mulVec, hx, replicateRow_mulVec_eq_const]
  have hzero : star z ⬝ᵥ (Q *ᵥ z) = 0 := by
    simp [hQz, z, dotProduct, Fintype.sum_sum_type]
  have hker := hQ.dotProduct_mulVec_zero_iff.mp hzero
  change Q *ᵥ z = 0 at hker
  simpa [hQz] using congrFun hker (.inr ())

private theorem right_deficit_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (h k : ι → ℝ)
    (hskew : Kᵀ = -K) (hsat : Kᵀ * K + vecMulVec k k + vecMulVec h h = 1)
    (hB : let B := fromBlocks K (replicateCol Unit h) (replicateRow Unit k) 0
          (1 - Bᵀ * B).PosSemidef) :
    K *ᵥ h = 0 ∧ h ⬝ᵥ h ≤ 1 := by
  let B := fromBlocks K (replicateCol Unit h) (replicateRow Unit k) 0
  let Q : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := 1 - Bᵀ * B
  have hQ : Q.PosSemidef := hB
  have hcorner : 1 - (Kᵀ * K + vecMulVec k k) = vecMulVec h h :=
    sub_eq_of_eq_add (by rw [← hsat]; abel)
  have hrow : - (replicateRow Unit h * K) = replicateRow Unit (K *ᵥ h) := by
    rw [← replicateRow_vecMul, ← mulVec_transpose, hskew, neg_mulVec]
    ext i j
    simp
  have hblocks :
      Q = fromBlocks (vecMulVec h h) (-(Kᵀ * replicateCol Unit h))
        (replicateRow Unit (K *ᵥ h)) (1 - replicateRow Unit h * replicateCol Unit h) := by
    dsimp only [Q, B]
    rw [fromBlocks_transpose, transpose_replicateCol, transpose_replicateRow,
      transpose_zero, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← vecMulVec_eq Unit]
    rw [← fromBlocks_one (l := ι) (m := Unit) (α := ℝ), sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, ← sub_eq_add_neg, hcorner, zero_add, zero_add, hrow, ← sub_eq_add_neg]
  have horth : h ⬝ᵥ (K *ᵥ h) = 0 := by
    have heq := dotProduct_transpose_mulVec K h h
    rw [hskew, neg_mulVec, dotProduct_neg] at heq
    linarith only [heq]
  -- The border row, tested on its own skew image, has zero squared norm.
  refine ⟨dotProduct_self_eq_zero.mp
    (border_dot_eq_zero_of_rank_one_corner h (K *ᵥ h) (K *ᵥ h) _ _ (hblocks ▸ hQ) horth), ?_⟩
  have hdiag := hQ.diag_nonneg (i := Sum.inr ())
  simpa [hblocks, sub_nonneg] using hdiag

/-- On a saturated skew slice the two contraction deficits give both border annihilations. -/
private theorem saturated_retained_block_annihilations (K : M4) (h k : V4)
    (hskew : Kᵀ = -K) (hsat : Kᵀ * K + vecMulVec k k + vecMulVec h h = 1)
    (hright : let B := fromBlocks K (replicateCol Unit h) (replicateRow Unit k) 0
              (1 - Bᵀ * B).PosSemidef)
    (hleft : let B := fromBlocks K (replicateCol Unit h) (replicateRow Unit k) 0
             (1 - B * Bᵀ).PosSemidef) :
    K *ᵥ h = 0 ∧ K *ᵥ k = 0 := by
  obtain ⟨hKh, _⟩ := right_deficit_border K h k hskew hsat hright
  -- Transposing the slice exchanges the two borders.
  have hskewT : (Kᵀ)ᵀ = -(Kᵀ) := by simp [hskew]
  have hcomm : K * Kᵀ = Kᵀ * K := by simp [hskew]
  have hsatT : (Kᵀ)ᵀ * Kᵀ + vecMulVec h h + vecMulVec k k = 1 := by
    rw [transpose_transpose, hcomm, add_right_comm]
    exact hsat
  have hleftT : let B := fromBlocks Kᵀ (replicateCol Unit k) (replicateRow Unit h) 0
                (1 - Bᵀ * B).PosSemidef := by
    dsimp at hleft ⊢
    simpa only [fromBlocks_transpose, transpose_replicateCol, transpose_replicateRow,
      transpose_zero, transpose_transpose] using hleft
  obtain ⟨hKTk, _⟩ := right_deficit_border Kᵀ k h hskewT hsatT hleftT
  have hKk : K *ᵥ k = 0 := by simpa [hskew, neg_mulVec] using hKTk
  exact ⟨hKh, hKk⟩

end RetainedBlock

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
