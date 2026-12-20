/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRigidityCancellation
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Aligned five-by-five pencil rigidity on a saturated transverse plane. -/

import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import D5.S3.StatisticalMechanics.BoseSelectionCubicTwoBathRefutation
import D5.S3.StatisticalMechanics.BoseSelectionFixedBathConstruction
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Util.TermReduce

/-!
# Rigidity of aligned real five-by-five pencils

Pfaffian cancellation on a saturated transverse plane yields a unit slice
with zero retained block and energy at most two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds (skew_trace_defect_lower)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (energy energy_eq_trace)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

section BorderedCancellation

private abbrev V4 := Fin 4 → ℝ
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
  have bh := bound (h ⬝ᵥ h) _ (dotProduct_star_self_nonneg h) eh
  have bk := bound (k ⬝ᵥ k) (h ⬝ᵥ k) (dotProduct_star_self_nonneg k) (by linarith only [ek])
  by_cases hq0 : q = 0
  · left
    exact ⟨dotProduct_self_eq_zero.mp (le_antisymm (hq0 ▸ bh) (dotProduct_star_self_nonneg h)),
      dotProduct_self_eq_zero.mp (le_antisymm (hq0 ▸ bk) (dotProduct_star_self_nonneg k))⟩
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
    exact ((posSemidef_vecMulVec_self_star h).add
      (posSemidef_vecMulVec_self_star k)).smul (mul_self_nonneg r)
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

@[inherit_doc phi] noncomputable def Internal.borderContraction
    (K : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) : ℝ := delta% (phi K b c)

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
  exact D5.S3.StatisticalMechanics.BoseSelectionFixedBathConstruction.det_skew_four K
    (fun i j => congrFun (congrFun hs i) j)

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

section AlignedPencil

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev I5 := Fin 4 ⊕ Unit
private abbrev M5 := Matrix I5 I5 ℝ

private theorem dot_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Bᵀ * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Saturation at one coefficient determines its entire column of the evaluation Gram. -/
private theorem coefficient_gram_column {n m : Type*} [Fintype n] [Fintype m]
    (F : (n → ℝ) →ₗ[ℝ] (m → ℝ)) (q : ℝ)
    (hcap : ∀ z, F z ⬝ᵥ F z ≤ q * (z ⬝ᵥ z)) (a : n → ℝ)
    (hsat : F a ⬝ᵥ F a = q * (a ⬝ᵥ a)) (b : n → ℝ) :
    F a ⬝ᵥ F b = q * (a ⬝ᵥ b) := by
  classical
  let B := LinearMap.toMatrix' F
  have hB (z : n → ℝ) : B *ᵥ z = F z :=
    DFunLike.congr_fun (Matrix.toLin'_toMatrix' F) z
  let D : Matrix n n ℝ := q • 1 - Bᵀ * B
  have hD : D.PosSemidef := by
    refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, ?_⟩
    · change Dᵀ = D
      simp [D, transpose_mul]
    · intro z
      simpa only [star_trivial, D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dot_mulVec_sq, hB] using sub_nonneg.mpr (hcap z)
  have hz : D *ᵥ a = 0 := hD.dotProduct_mulVec_zero_iff.mp (by
    simp only [star_trivial, D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dot_mulVec_sq, hB, hsat, sub_self])
  have ht := congrArg (fun w => b ⬝ᵥ w) hz
  simp only [D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec, hB, dotProduct_zero] at ht
  rw [dotProduct_comm a b]
  exact (sub_eq_zero.mp ht).symm

private theorem skew_of_quadratic_zero (K : M4)
    (h : ∀ x, x ⬝ᵥ K *ᵥ x = 0) : Kᵀ = -K := by
  have hbilin (x y : V 4) : x ⬝ᵥ K *ᵥ y + y ⬝ᵥ K *ᵥ x = 0 := by
    have hxy := h (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h, zero_add, add_zero] at hxy
    simpa only [add_comm] using hxy
  ext i j
  have hentry := hbilin (Pi.single j 1) (Pi.single i 1)
  change K j i = -K i j
  apply add_eq_zero_iff_eq_neg.mp
  simpa [mulVec_single, single_dotProduct] using hentry

private theorem dot_skew_zero (K : M4) (hK : Kᵀ = -K) (x : V 4) :
    x ⬝ᵥ K *ᵥ x = 0 := by
  have h := dotProduct_transpose_mulVec K x x
  rw [hK, neg_mulVec, dotProduct_neg] at h
  linarith only [h]

private theorem dot_orthogonal_mulVec (K : M4) (hK : Kᵀ * K = 1) (x y : V 4) :
    (K *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_comm (K *ᵥ x), ← dotProduct_transpose_mulVec K x (K *ᵥ y),
    mulVec_mulVec, hK, one_mulVec]

/-- Two retained skew isometries with pointwise perpendicular outputs anticommute. -/
private theorem anticommute_of_evaluation (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hcross : ∀ x : V 4, (J *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0) :
    J * K = -(K * J) := by
  have hs : (Jᵀ * K)ᵀ = -(Jᵀ * K) := skew_of_quadratic_zero _ fun x => by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    exact hcross x
  simpa [transpose_mul, hJ, hK] using hs.symm

private theorem quaternion_product_skew (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hanti : J * K = -(K * J)) : (J * K)ᵀ = -(J * K) := by
  rw [transpose_mul, hK, hJ, neg_mul_neg, hanti, neg_neg]

private theorem quaternion_product_isometry (J K : M4) (hJ : Jᵀ * J = 1)
    (hK : Kᵀ * K = 1) : (J * K)ᵀ * (J * K) = 1 := by
  rw [transpose_mul, mul_assoc, ← mul_assoc Jᵀ, hJ, one_mul, hK]

private theorem quaternion_frame (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) (hanti : J * K = -(K * J))
    (x : V 4) :
    let W : M4 := Matrix.of fun i j => (![x, J *ᵥ x, K *ᵥ x, (J * K) *ᵥ x] : Fin 4 → V 4) j i
    Wᵀ * W = (x ⬝ᵥ x) • 1 := by
  let Q := J * K
  have hq := quaternion_product_skew J K hJ hK hanti
  have hqo := quaternion_product_isometry J K hj hk
  have hjx := dot_skew_zero J hJ x
  have hkx := dot_skew_zero K hK x
  have hqx := dot_skew_zero Q hq x
  have hjk : (J *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0 := by
    rw [dotProduct_comm (J *ᵥ x), ← dotProduct_transpose_mulVec J x (K *ᵥ x),
      hJ, neg_mulVec, dotProduct_neg, mulVec_mulVec, hqx, neg_zero]
  have hjq : (J *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
    rw [show Q *ᵥ x = J *ᵥ K *ᵥ x from (mulVec_mulVec x J K).symm,
      dot_orthogonal_mulVec J hj, hkx]
  have hkq : (K *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
    change (K *ᵥ x) ⬝ᵥ (J * K) *ᵥ x = 0
    rw [hanti, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dot_orthogonal_mulVec K hk, hjx, neg_zero]
  intro W
  ext i j
  change (![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x] : Fin 4 → V 4) i ⬝ᵥ
    (![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x] : Fin 4 → V 4) j = ((x ⬝ᵥ x) • (1 : M4)) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, hjx, hkx, hqx, hjk, hjq, hkq,
      dot_orthogonal_mulVec J hj, dot_orthogonal_mulVec K hk, dot_orthogonal_mulVec Q hqo,
      dotProduct_comm]

/-- Pointwise orthogonality to the first three quaternionic directions forces a single
scalar multiple of the fourth as a linear operator. -/
private theorem scalar_of_quaternion_perpendicular (J K T : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) (hanti : J * K = -(K * J))
    (h₀ : ∀ x : V 4, x ⬝ᵥ (T *ᵥ x) = 0)
    (h₁ : ∀ x : V 4, (J *ᵥ x) ⬝ᵥ (T *ᵥ x) = 0)
    (h₂ : ∀ x : V 4, (K *ᵥ x) ⬝ᵥ (T *ᵥ x) = 0) :
    ∃ c : ℝ, T = c • (J * K) := by
  let Q := J * K
  have hQ : Qᵀ * Q = 1 := quaternion_product_isometry J K hj hk
  have hpoint (x : V 4) (hx : x ≠ 0) : ∃ c : ℝ, T *ᵥ x = c • (Q *ᵥ x) := by
    let v : Fin 4 → V 4 := ![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x]
    let W : M4 := Matrix.of fun i j => v j i
    have hW : Wᵀ * W = (x ⬝ᵥ x) • 1 := quaternion_frame J K hJ hK hj hk hanti x
    have hn : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
    have hu : IsUnit Wᵀ := isUnit_of_mul_isUnit_left (by
      rw [hW]
      rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hn))
    let c := (Q *ᵥ x ⬝ᵥ T *ᵥ x) / (x ⬝ᵥ x)
    refine ⟨c, mulVec_injective_iff_isUnit.mpr hu ?_⟩
    have he (i : Fin 4) : v i ⬝ᵥ v 3 = ((x ⬝ᵥ x) • (1 : M4)) i 3 :=
      congrArg (fun M : M4 => M i 3) hW
    ext i
    change v i ⬝ᵥ T *ᵥ x = v i ⬝ᵥ (c • (Q *ᵥ x))
    rw [dotProduct_smul, smul_eq_mul, show Q *ᵥ x = v 3 from rfl, he]
    fin_cases i
    · simpa [v] using h₀ x
    · simpa [v] using h₁ x
    · simpa [v] using h₂ x
    · simp [v, c, Matrix.smul_apply, div_mul_cancel₀ _ hn]
  let S := (Qᵀ * T).mulVecLin
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := S) fun x => by
      by_cases hx : x = 0
      · intro hi
        exact hi.ne_zero (0 : Fin 2) hx
      obtain ⟨a, ha⟩ := hpoint x hx
      apply fun h => (LinearIndependent.pair_iff' hx).mp h a ?_
      change a • x = (Qᵀ * T) *ᵥ x
      rw [← mulVec_mulVec, ha, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]
  refine ⟨c, ext_of_mulVec_single fun i => ?_⟩
  let x : V 4 := Pi.single i 1
  have hu : IsUnit Qᵀ := isUnit_of_mul_isUnit_left (hQ ▸ isUnit_one)
  apply mulVec_injective_iff_isUnit.mpr hu
  change Qᵀ *ᵥ T *ᵥ x = Qᵀ *ᵥ (c • Q) *ᵥ x
  have he := DFunLike.congr_fun hc x
  change (Qᵀ * T) *ᵥ x = c • x at he
  rw [mulVec_mulVec, he, smul_mulVec, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]

private def retained : M5 →ₗ[ℝ] M4 where
  toFun B := B.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def padded (x : V 4) : I5 → ℝ := Sum.elim x 0

private def pureBlock (L : M4) : M5 := fromBlocks L 0 0 0

private theorem retained_mulVec (B : M5) (x : V 4) :
    (B *ᵥ padded x) ∘ Sum.inl = retained B *ᵥ x := by
  funext i
  simp [mulVec, dotProduct, padded, retained, Fintype.sum_sum_type, toBlocks₁₁]

private theorem pureBlock_mulVec (L : M4) (x : V 4) :
    pureBlock L *ᵥ padded x = padded (L *ᵥ x) := by
  funext i
  cases i <;> simp [pureBlock, mulVec, dotProduct, Fintype.sum_sum_type, padded]

private theorem dot_padded (x : V 4) (y : I5 → ℝ) :
    padded x ⬝ᵥ y = x ⬝ᵥ (y ∘ Sum.inl) := by
  simp [dotProduct, padded, Fintype.sum_sum_type]

private theorem retained_gram (A : V 5 →ₗ[ℝ] M5)
    (hcap : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a b : V 5) (L : M4) (ha : a ⬝ᵥ a = 1)
    (hA : A a = pureBlock L) (hL : Lᵀ * L = 1) (x : V 4) :
    (L *ᵥ x) ⬝ᵥ (retained (A b) *ᵥ x) = (a ⬝ᵥ b) * (x ⬝ᵥ x) := by
  let F : V 5 →ₗ[ℝ] (I5 → ℝ) := (mulVecBilin ℝ ℝ).flip (padded x) ∘ₗ A
  have hFa : F a = padded (L *ᵥ x) := by
    change A a *ᵥ padded x = _
    rw [hA, pureBlock_mulVec]
  have hq : padded x ⬝ᵥ padded x = x ⬝ᵥ x := dot_padded x _
  have hs : F a ⬝ᵥ F a = (x ⬝ᵥ x) * (a ⬝ᵥ a) := by
    rw [hFa, dot_padded, ha, mul_one]
    exact dot_orthogonal_mulVec L hL x x
  have hh := coefficient_gram_column F (x ⬝ᵥ x) (fun z => by
    change (A z *ᵥ padded x) ⬝ᵥ (A z *ᵥ padded x) ≤ _
    simpa only [mul_comm (x ⬝ᵥ x), hq] using hcap z (padded x)) a hs b
  rw [hFa, dot_padded] at hh
  change _ ⬝ᵥ ((A b *ᵥ padded x) ∘ Sum.inl) = _ at hh
  rw [retained_mulVec, mul_comm] at hh
  exact hh

/-- All retained blocks of one pencil lie in the same unital quaternion span. -/
private theorem common_quaternion_span (A : V 5 →ₗ[ℝ] M5)
    (hcap : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a b c : V 5) (J K : M4)
    (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1) (hcc : c ⬝ᵥ c = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (hA : A a = pureBlock 1) (hB : A b = pureBlock J) (hC : A c = pureBlock K)
    (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) :
    J * K = -(K * J) ∧ ∀ z, ∃ t : ℝ,
      retained (A z) = (a ⬝ᵥ z) • 1 + (b ⬝ᵥ z) • J + (c ⬝ᵥ z) • K + t • (J * K) := by
  have g₀ := fun z => retained_gram A hcap a z 1 haa hA (by simp)
  have g₁ := fun z => retained_gram A hcap b z J hbb hB hj
  have g₂ := fun z => retained_gram A hcap c z K hcc hC hk
  have hanti : J * K = -(K * J) := anticommute_of_evaluation J K hJ hK fun x => by
    have h := g₁ c x
    change (J *ᵥ x) ⬝ᵥ (A c).toBlocks₁₁ *ᵥ x = _ at h
    simpa [hC, pureBlock, hbc] using h
  refine ⟨hanti, fun z => ?_⟩
  let w := z - ((a ⬝ᵥ z) • a + (b ⬝ᵥ z) • b + (c ⬝ᵥ z) • c)
  have hwa : a ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, haa, hab, hac]
  have hwb : b ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, hbb, hbc, dotProduct_comm b a, hab]
  have hwc : c ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, hcc, dotProduct_comm c a,
      dotProduct_comm c b, hac, hbc]
  obtain ⟨t, ht⟩ := scalar_of_quaternion_perpendicular J K (retained (A w)) hJ hK hj hk hanti
    (fun x => by simpa [one_mulVec, hwa] using g₀ w x)
    (fun x => by simpa [hwb] using g₁ w x)
    (fun x => by simpa [hwc] using g₂ w x)
  have hz : z = (a ⬝ᵥ z) • a + (b ⬝ᵥ z) • b + (c ⬝ᵥ z) • c + w := by dsimp [w]; abel
  have he := congrArg (retained ∘ₗ A) hz
  refine ⟨t, ?_⟩
  simpa only [LinearMap.comp_apply, map_add, map_smul, hA, hB, hC, ht,
    show ∀ L, retained (pureBlock L) = L from fun _ => rfl] using he

private theorem kernel_of_common_span (A : V 5 →ₗ[ℝ] M5) (a b c : V 5) (J K : M4)
    (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1)
    (hanti : J * K = -(K * J))
    (hspan : ∀ z, ∃ t : ℝ,
      retained (A z) = (a ⬝ᵥ z) • 1 + (b ⬝ᵥ z) • J + (c ⬝ᵥ z) • K + t • (J * K)) :
    ∃ z : V 5, z ⬝ᵥ z = 1 ∧ retained (A z) = 0 := by
  let x : V 4 := Pi.single 0 1
  have hxx : x ⬝ᵥ x = 1 := by simp [x]
  let F := (mulVecBilin ℝ ℝ).flip x ∘ₗ retained ∘ₗ A
  have hker : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he : retained (A z) *ᵥ x = 0 := LinearMap.mem_ker.mp hz
  obtain ⟨t, ht⟩ := hspan z
  let W : M4 := Matrix.of fun i j =>
    (![x, J *ᵥ x, K *ᵥ x, (J * K) *ᵥ x] : Fin 4 → V 4) j i
  have hW : Wᵀ * W = 1 := by
    simpa only [hxx, one_smul] using quaternion_frame J K hJ hK hj hk hanti x
  let d : V 4 := ![a ⬝ᵥ z, b ⬝ᵥ z, c ⬝ᵥ z, t]
  have hd : W *ᵥ d = 0 := by
    rw [ht] at he
    convert he using 1
    rw [add_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
      smul_mulVec, one_mulVec]
    ext i
    change ∑ j : Fin 4, W i j * d j = _
    simp [W, d, Fin.sum_univ_succ, mul_comm, add_assoc]
  have hd0 : d = 0 := by
    rw [← one_mulVec d, ← hW, ← mulVec_mulVec, hd, mulVec_zero]
  have hcoeff (i : Fin 4) : d i = 0 := congrFun hd0 i
  have hzero : retained (A z) = 0 := by
    rw [ht]
    simp only [show a ⬝ᵥ z = 0 from hcoeff 0, show b ⬝ᵥ z = 0 from hcoeff 1,
      show c ⬝ᵥ z = 0 from hcoeff 2, show t = 0 from hcoeff 3, zero_smul, add_zero]
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dotProduct_star_self_nonneg z)
    (Ne.symm (fun h => hn (dotProduct_self_eq_zero.mp h)))
  refine ⟨(Real.sqrt (z ⬝ᵥ z))⁻¹ • z, ?_, by simp [hzero]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  nlinarith [Real.sq_sqrt hpos.le]

private def borderBlock (L : M4) (h k : V 4) : M5 :=
  fromBlocks L (replicateCol Unit h) (replicateRow Unit k) 0

private theorem border_energy (e : I5 ≃ Fin 5) (L : M4) (h k : V 4) :
    energy (reindex e e (borderBlock L h k)) =
      (Lᵀ * L + vecMulVec k k + vecMulVec h h).trace := by
  rw [energy_eq_trace, transpose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv _ _ _ e.symm, show ∀ M : M5, (M.submatrix e.symm e.symm).trace = M.trace
      from fun M => Equiv.sum_comp e.symm (fun i => M i i), borderBlock,
    fromBlocks_transpose, transpose_replicateRow, transpose_replicateCol, transpose_zero,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← vecMulVec_eq Unit,
    trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, Fintype.sum_unique, replicateRow_mul_replicateCol_apply]
  change (Lᵀ * L + vecMulVec k k).trace + h ⬝ᵥ h =
    (Lᵀ * L + vecMulVec k k + vecMulVec h h).trace
  simp only [trace_add, trace_vecMulVec]

private theorem deficit_of_cap {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (q : ℝ) (h : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ q * (x ⬝ᵥ x)) :
    (q • 1 - Bᵀ * B).PosSemidef := by
  refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, fun x => ?_⟩
  · change (q • 1 - Bᵀ * B)ᵀ = q • 1 - Bᵀ * B
    simp [transpose_mul]
  · simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dot_mulVec_sq] using sub_nonneg.mpr (h x)

private theorem energy_le_two_of_retained_zero (e : I5 ≃ Fin 5) (B : M5)
    (hB : retained B = 0)
    (hr : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ x)
    (hl : ∀ x, (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) ≤ x ⬝ᵥ x) :
    energy (reindex e e B) ≤ 2 := by
  let last : I5 := Sum.inr ()
  let v : I5 → ℝ := Pi.single last 1
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have col := hr v
  have row := hl v
  rw [hv, show B *ᵥ v = B.col last by simp [v, mulVec_single]] at col
  rw [hv, show Bᵀ *ᵥ v = Bᵀ.col last by simp [v, mulVec_single]] at row
  have hzero (i j : Fin 4) : B (Sum.inl i) (Sum.inl j) = 0 :=
    congrArg (fun M : M4 => M i j) hB
  rw [energy_eq_trace, transpose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv _ _ _ e.symm, show ∀ M : M5, (M.submatrix e.symm e.symm).trace = M.trace
      from fun M => Equiv.sum_comp e.symm (fun i => M i i)]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, hzero, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [dotProduct, Matrix.col_apply, transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, last] at col row
  linarith [mul_self_nonneg (B (Sum.inr ()) (Sum.inr ()))]

private def upperBorder : M5 →ₗ[ℝ] V 4 where
  toFun B i := B (.inl i) (.inr ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lowerBorder : M5 →ₗ[ℝ] V 4 where
  toFun B i := B (.inr ()) (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def SchurDefect (B : M5) : M4 :=
  1 - ((retained B)ᵀ * retained B + vecMulVec (lowerBorder B) (lowerBorder B) +
    vecMulVec (upperBorder B) (upperBorder B))

private theorem borderBlock_eq (B : M5) (hd : B (.inr ()) (.inr ()) = 0) :
    B = borderBlock (retained B) (upperBorder B) (lowerBorder B) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · cases j; rfl
  · cases i; rfl
  · cases i; cases j; exact hd

private theorem transverse_unit (e : I5 ≃ Fin 5) (B : M5)
    (hd : B (.inr ()) (.inr ()) = 0) (hskew : (retained B)ᵀ = -retained B)
    (hSchur : (SchurDefect B).PosSemidef) (henergy : 4 ≤ energy (reindex e e B))
    (hr : (1 - Bᵀ * B).PosSemidef) (hl : (1 - B * Bᵀ).PosSemidef) :
    let K := retained B
    let h := upperBorder B
    let k := lowerBorder B
    Kᵀ * K + vecMulVec h h + vecMulVec k k = 1 ∧ K *ᵥ h = 0 ∧ K *ᵥ k = 0 := by
  dsimp only
  have htrace : (SchurDefect B).trace = 4 - energy (reindex e e B) := by
    rw [show reindex e e B = reindex e e (borderBlock (retained B) (upperBorder B) (lowerBorder B))
      from congrArg (reindex e e) (borderBlock_eq B hd), border_energy]
    simp only [SchurDefect, trace_sub, trace_one, Fintype.card_fin, Nat.cast_ofNat]
  have hz : SchurDefect B = 0 :=
    hSchur.trace_eq_zero_iff.mp
      (le_antisymm (by linarith only [htrace, henergy]) hSchur.trace_nonneg)
  have hs := (sub_eq_zero.mp hz).symm
  change (retained B)ᵀ * retained B + vecMulVec (lowerBorder B) (lowerBorder B) +
    vecMulVec (upperBorder B) (upperBorder B) = 1 at hs
  refine ⟨by rw [add_right_comm, hs], ?_⟩
  have hblock := borderBlock_eq B hd
  exact saturated_retained_block_annihilations (retained B) (upperBorder B) (lowerBorder B)
    hskew hs
    (by change (1 - (borderBlock _ _ _)ᵀ * borderBlock _ _ _).PosSemidef
        rwa [← hblock])
    (by change (1 - borderBlock _ _ _ * (borderBlock _ _ _)ᵀ).PosSemidef
        rwa [← hblock])

private theorem transverse_homogeneous
    (K : V 2 →ₗ[ℝ] M4) (h k : V 2 →ₗ[ℝ] V 4)
    (hu : ∀ z, z ⬝ᵥ z = 1 →
      (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = 1 ∧
      K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0) (z : V 2) :
    (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = (z ⬝ᵥ z) • 1 ∧
    K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dotProduct_star_self_nonneg z)
    (Ne.symm (fun h => hz (dotProduct_self_eq_zero.mp h)))
  let r := Real.sqrt (z ⬝ᵥ z)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r * r = z ⬝ᵥ z := by simpa only [pow_two] using Real.sq_sqrt hpos.le
  let w : V 2 := r⁻¹ • z
  have hw : w ⬝ᵥ w = 1 := by
    dsimp only [w]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
    field_simp
  have hzw : z = r • w := by simp [w, smul_smul, hr]
  obtain ⟨hs, hh, hk⟩ := hu w hw
  have hK : K z = r • K w := by rw [← map_smul, ← hzw]
  have hH : h z = r • h w := by rw [← map_smul, ← hzw]
  have hL : k z = r • k w := by rw [← map_smul, ← hzw]
  rw [hK, hH, hL]
  simp only [transpose_smul, smul_mul_smul, smul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_mulVec, mulVec_smul, hh, hk, smul_zero, and_self, and_true]
  rw [← smul_add, ← smul_add, hs, hsq]

/-- Core rigidity after one common alignment. The transverse Schur bound is isolated in
the hypothesis so the proof can also consume an independently derived bound. -/
private theorem aligned_pencil_rigidity_of_schur (e : I5 ≃ Fin 5) (A : V 5 →ₗ[ℝ] M5)
    (hr : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (hl : ∀ z x, ((A z)ᵀ *ᵥ x) ⬝ᵥ ((A z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a : V 5) (haa : a ⬝ᵥ a = 1) (ha : A a = pureBlock 1)
    (p : V 2 →ₗ[ℝ] V 5) (hp : ∀ z w, p z ⬝ᵥ p w = z ⬝ᵥ w)
    (hperp : ∀ z, a ⬝ᵥ p z = 0) (hcorner : ∀ z, A (p z) (.inr ()) (.inr ()) = 0)
    (henergy : ∀ z, z ⬝ᵥ z = 1 → 4 ≤ energy (reindex e e (A (p z))))
    (hSchur : ∀ z, z ⬝ᵥ z = 1 → (SchurDefect (A (p z))).PosSemidef) :
    ∃ z : V 5, z ⬝ᵥ z = 1 ∧ retained (A z) = 0 ∧ energy (reindex e e (A z)) ≤ 2 := by
  let K := retained ∘ₗ A ∘ₗ p
  let h := upperBorder ∘ₗ A ∘ₗ p
  let k := lowerBorder ∘ₗ A ∘ₗ p
  have hs (z : V 2) : (K z)ᵀ = -K z :=
    skew_of_quadratic_zero (K z) fun x => by
      simpa [K, one_mulVec, hperp z] using retained_gram A hr a (p z) 1 haa ha (by simp) x
  have hu (z : V 2) (hz : z ⬝ᵥ z = 1) :
      (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = 1 ∧
      K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0 := by
    have hq : p z ⬝ᵥ p z = 1 := (hp z z).trans hz
    exact transverse_unit e (A (p z)) (hcorner z) (hs z) (hSchur z hz) (henergy z hz)
      (by simpa only [hq, one_smul] using deficit_of_cap _ _ (hr (p z)))
      (by simpa only [hq, one_smul, transpose_transpose] using deficit_of_cap _ _ (hl (p z)))
  have H := transverse_homogeneous K h k hu
  obtain ⟨hh, hk, ho⟩ := pfaffian_cancellation K h k hs
    (fun z => (H z).1) (fun z => (H z).2.1) (fun z => (H z).2.2)
  have hb (z : V 2) : A (p z) = pureBlock (K z) := by
    have hu : upperBorder (A (p z)) = 0 := DFunLike.congr_fun hh z
    have hl : lowerBorder (A (p z)) = 0 := DFunLike.congr_fun hk z
    calc
      A (p z) = borderBlock (K z) (upperBorder (A (p z))) (lowerBorder (A (p z))) :=
        borderBlock_eq _ (hcorner z)
      _ = pureBlock (K z) := by simp [hu, hl, pureBlock, borderBlock]
  let b : V 2 := Pi.single 0 1
  let c : V 2 := Pi.single 1 1
  have hbb : b ⬝ᵥ b = 1 := by simp [b]
  have hcc : c ⬝ᵥ c = 1 := by simp [c]
  have hj : (K b)ᵀ * K b = 1 := by simpa only [hbb, one_smul] using ho b
  have hk' : (K c)ᵀ * K c = 1 := by simpa only [hcc, one_smul] using ho c
  obtain ⟨hanti, hspan⟩ := common_quaternion_span A hr a (p b) (p c) (K b) (K c)
    haa ((hp b b).trans hbb) ((hp c c).trans hcc) (hperp b) (hperp c)
    ((hp b c).trans (by simp [b, c])) ha (hb b) (hb c) (hs b) (hs c) hj hk'
  obtain ⟨z, hz, hz0⟩ := kernel_of_common_span A a (p b) (p c) (K b) (K c)
    (hs b) (hs c) hj hk' hanti hspan
  exact ⟨z, hz, hz0, energy_le_two_of_retained_zero e (A z) hz0
    (by simpa only [hz, one_mul] using hr z) (by simpa only [hz, one_mul] using hl z)⟩

private theorem dot_bordered (x y : V 4) (r s : ℝ) :
    Sum.elim x (fun _ : Unit => r) ⬝ᵥ Sum.elim y (fun _ : Unit => s) = x ⬝ᵥ y + r * s := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- The Schur defect at a transverse slice follows from the contractive line
through the common aligned reference. The scalar corner of the slice is zero. -/
private theorem transverse_schur (L : M4) (h k : V 4) (hskew : Lᵀ = -L)
    (hcap : ∀ (t : ℝ) (v : I5 → ℝ),
      let B := pureBlock 1 + t • borderBlock L h k
      (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ (1 + t * t) * (v ⬝ᵥ v)) :
    (1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h)).PosSemidef := by
  refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, ?_⟩
  · change (1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h))ᵀ =
      1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h)
    simp [transpose_mul, transpose_vecMulVec]
  intro x
  let r := h ⬝ᵥ x
  let y := L *ᵥ x
  let f := fun t : ℝ => (x ⬝ᵥ x) + r*r - (y ⬝ᵥ y) - (k ⬝ᵥ x)^2 -
    2*r*(x ⬝ᵥ h) - 2*t*r*(y ⬝ᵥ h) + t^2*r^2*(1 - h ⬝ᵥ h)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have hnonzero (t : ℝ) (ht : t ≠ 0) : 0 ≤ f t := by
    let v := Sum.elim x (fun _ : Unit => t*r)
    let B := pureBlock 1 + t • borderBlock L h k
    have hB : B *ᵥ v = Sum.elim (x + t • y + (t*t*r) • h)
        (fun _ : Unit => t * (k ⬝ᵥ x)) := by
      change (pureBlock 1 + t • borderBlock L h k) *ᵥ v = _
      rw [add_mulVec, smul_mulVec]
      dsimp only [pureBlock, borderBlock]
      rw [fromBlocks_mulVec, fromBlocks_mulVec]
      have hi : v ∘ Sum.inl = x := rfl
      have ho : v ∘ Sum.inr = fun _ => t*r := rfl
      rw [hi, ho]
      ext i
      rcases i with i | i
      · change _ = x i + t * y i + (t*t*r) * h i
        have hcol : (replicateCol Unit h *ᵥ (fun _ => t*r)) i = h i * (t*r) := by
          simp [mulVec, dotProduct, replicateCol_apply]
        simp [hcol, y, Pi.add_apply, Pi.smul_apply]
        ring
      · cases i
        simp [replicateRow_mulVec_eq_const, Pi.add_apply, Pi.smul_apply]
    have hc := hcap t v
    change (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ (1 + t*t) * (v ⬝ᵥ v) at hc
    rw [hB, dot_bordered, show v ⬝ᵥ v = (x ⬝ᵥ x) + (t*r)*(t*r) from dot_bordered x x _ _] at hc
    have hz : x ⬝ᵥ y = 0 := dot_skew_zero L hskew x
    have hpoly :
        (1 + t*t) * ((x ⬝ᵥ x) + (t*r)*(t*r)) -
          ((x + t • y + (t*t*r) • h) ⬝ᵥ (x + t • y + (t*t*r) • h) +
            (t * (k ⬝ᵥ x)) * (t * (k ⬝ᵥ x))) = t^2 * f t := by
      simp only [f, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_comm y x, dotProduct_comm h x, dotProduct_comm h y, hz]
      ring
    exact nonneg_of_mul_nonneg_right (hpoly ▸ sub_nonneg.mpr hc) (sq_pos_of_ne_zero ht)
  have hzero : 0 ≤ f 0 := by
    have hclosed : IsClosed {t : ℝ | 0 ≤ f t} := isClosed_le continuous_const hc
    have hsub : ({0} : Set ℝ)ᶜ ⊆ {t : ℝ | 0 ≤ f t} :=
      fun t ht => hnonzero t (by simpa using ht)
    apply hclosed.closure_subset_iff.mpr hsub
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  simp only [f, zero_mul, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero] at hzero
  simp only [star_trivial, sub_mulVec, one_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    dot_mulVec_sq, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm x k, dotProduct_comm x h]
  dsimp only [r, y] at hzero
  rw [dotProduct_comm x h] at hzero
  nlinarith only [hzero]

/-- Exact rigidity for an aligned pencil with an isometrically parameterized transverse
plane of zero corner and unit energy at least four. -/
theorem aligned_pencil_rigidity (e : (Fin 4 ⊕ Unit) ≃ Fin 5)
    (A : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 4 ⊕ Unit) (Fin 4 ⊕ Unit) ℝ)
    (hr : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (hl : ∀ z x, ((A z)ᵀ *ᵥ x) ⬝ᵥ ((A z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a : Fin 5 → ℝ) (haa : a ⬝ᵥ a = 1) (ha : A a = fromBlocks 1 0 0 0)
    (p : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (hp : ∀ z w, p z ⬝ᵥ p w = z ⬝ᵥ w)
    (hperp : ∀ z, a ⬝ᵥ p z = 0) (hcorner : ∀ z, A (p z) (.inr ()) (.inr ()) = 0)
    (henergy : ∀ z, z ⬝ᵥ z = 1 → 4 ≤ energy (reindex e e (A (p z)))) :
    ∃ z : Fin 5 → ℝ, z ⬝ᵥ z = 1 ∧ (A z).toBlocks₁₁ = 0 ∧ energy (reindex e e (A z)) ≤ 2 := by
  apply aligned_pencil_rigidity_of_schur e A hr hl a haa ha p hp hperp hcorner henergy
  intro z hz
  have hs : (retained (A (p z)))ᵀ = -retained (A (p z)) :=
    skew_of_quadratic_zero _ fun x => by
      simpa [one_mulVec, hperp z] using retained_gram A hr a (p z) 1 haa ha (by simp) x
  apply transverse_schur _ _ _ hs
  intro t v
  have hnorm : (a + t • p z) ⬝ᵥ (a + t • p z) = 1 + t*t := by
    simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, haa, hperp z,
      dotProduct_comm (p z) a, hp z z, hz]
  have hc := hr (a + t • p z) v
  rw [hnorm, map_add, map_smul, ha] at hc
  rw [show A (p z) = borderBlock _ _ _ from borderBlock_eq _ (hcorner z)] at hc
  exact hc

end AlignedPencil

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
