/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The comoving Pell step preserves the positive chart with a row-dependent cap. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative-minus cap for one Pell pinch and square

The comoving matrix step preserves the positive chart and sends a common bound
on the two relative minus coordinates to the row-dependent cap.
-/

set_option warningAsError true
set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

noncomputable section

def mobius (e x : ℚ) : ℚ := (e + x) / (1 + e * x)

private theorem mobius_abs_le {e x M : ℚ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hM : 0 ≤ M) (hM₁ : M < 1) (hx : |x| ≤ M) :
    |mobius e x| ≤ mobius e M := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have heM : e * M < 1 := (mul_le_of_le_one_left hM he₁).trans_lt hM₁
  have hdx : 0 < 1 + e * x := by
    linarith only [heM, mul_le_mul_of_nonneg_left hl he]
  have hdM : 0 < 1 + e * M := by positivity
  have he_sq : 0 ≤ 1 - e ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he₁) (show 0 ≤ 1 + e by positivity)]
  have hMx : 0 ≤ 1 + M * x := by
    have hM_sq := mul_lt_mul_of_pos_left hM₁ (show 0 < 1 + M by positivity)
    linarith only [mul_le_mul_of_nonneg_left hl hM, show M * M < 1 by nlinarith only [hM_sq]]
  apply abs_le.mpr
  constructor
  · rw [mobius, mobius, ← neg_div]
    apply (div_le_div_iff₀ hdM hdx).2
    have hxM : 0 ≤ x + M := by linarith only [hl]
    have heSq : 0 ≤ 1 + e ^ 2 := by positivity
    nlinarith only [mul_nonneg hxM heSq, mul_nonneg he hMx]
  · rw [mobius, mobius]
    apply (div_le_div_iff₀ hdx hdM).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) he_sq]

/-- The normalized square sends a shared bound on the pinched minus coordinates
to its square. The ratio (G = K/V) is formed before the square. -/
private theorem square_relativeMinusCap {U V J G q : ℚ} (hJ₀ : 0 ≤ J) (hJ : J ≤ q)
    (hG : |G| ≤ q) :
    let t' := (J ^ 2 + G ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
    0 ≤ t' ∧ t' ≤ q ^ 2 ∧ |J * G| ≤ q ^ 2 := by
  dsimp
  have hq := hJ₀.trans hJ
  have hJ_sq := pow_le_pow_left₀ hJ₀ hJ 2
  have hG_sq : G ^ 2 ≤ q ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg G) hG 2
  have hden : 0 < 1 + U ^ 2 + V ^ 2 := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).2 ?_, ?_⟩
  · nlinarith only [hJ_sq, mul_le_mul_of_nonneg_right hG_sq (sq_nonneg V),
      mul_nonneg (sq_nonneg q) (sq_nonneg U)]
  · rw [abs_mul, abs_of_nonneg hJ₀, pow_two]
    exact mul_le_mul hJ hG (abs_nonneg _) hq

/-- The two side-row signs have the same cap. -/
private theorem side_relativeMinusCap {e U V t h M : ℚ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (ht₀ : 0 ≤ t) (ht : t ≤ M) (hh : |h| ≤ M) (hM₁ : M < 1) :
    let J := mobius e t
    let G := mobius e h
    let q := mobius e M
    let t' := (J ^ 2 + G ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
    0 ≤ t' ∧ t' ≤ q ^ 2 ∧ |J * G| ≤ q ^ 2 := by
  have hJ₀ : 0 ≤ mobius e t := by unfold mobius; positivity
  have hM := ht₀.trans ht
  exact square_relativeMinusCap hJ₀
    (by simpa [abs_of_nonneg ht₀, abs_of_nonneg hJ₀] using
      mobius_abs_le he he₁ hM hM₁ (show |t| ≤ M by rwa [abs_of_nonneg ht₀]))
    (mobius_abs_le he he₁ hM hM₁ hh)

/-- Projective coordinates in the positive plus chart.
The fourth coordinate is the relative minus coordinate `h = d / v`. -/
structure Chart where
  u : ℚ
  v : ℚ
  t : ℚ
  h : ℚ

/-- Positivity of the plus coordinates and a shared cap on the minus coordinates. -/
def HasCap (M : ℚ) (p : Chart) : Prop :=
  0 < p.u ∧ 0 < p.v ∧ 0 ≤ p.t ∧ p.t ≤ M ∧ |p.h| ≤ M

/-- Book rows 1, 2, 3 correspond to indices 0, 1, 2. -/
private def sideSign (r : Fin 3) : ℚ := if r = 0 then 1 else -1

def retentionParameter (c : ℚ) : ℚ := (1 - c) / (1 + c)

/-- The two side pinches share a formula with their respective sign. -/
private def sidePinch (e sign : ℚ) (p : Chart) : Chart :=
  ⟨(1 - e) * p.u / (1 + e * p.t), (1 + e * (sign * p.h)) * p.v / (1 + e * p.t),
    mobius e p.t, sign * mobius e (sign * p.h)⟩

/-- The center pinch scales the plus difference and preserves its relative minus. -/
private def pinch (c : ℚ) (r : Fin 3) (p : Chart) : Chart :=
  if r = 2 then ⟨p.u, c * p.v, p.t, p.h⟩ else sidePinch (retentionParameter c) (sideSign r) p

/-- Projective squaring, with the pinched minus difference equal to `p.h * p.v`. -/
private def squareChart (p : Chart) : Chart :=
  let N := 1 + p.u ^ 2 + p.v ^ 2
  ⟨2 * p.u / N, 2 * p.v / N, (p.t ^ 2 + p.h ^ 2 * p.v ^ 2) / N, p.t * p.h⟩

private def step (c : ℚ) (r : Fin 3) (p : Chart) : Chart := squareChart (pinch c r p)

/-- The cap immediately after one row. -/
def rowCap (c : ℚ) (r : Fin 3) (M : ℚ) : ℚ :=
  if r = 2 then M ^ 2 else mobius (retentionParameter c) M ^ 2

/-- Both signed side rows and the center row preserve the positive chart and
send the shared cap to the exact row-dependent upper bound. -/
private theorem step_relativeMinusCap (r : Fin 3) {c M : ℚ} {p : Chart}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hM₁ : M < 1) (hp : HasCap M p) :
    HasCap (rowCap c r M) (step c r p) := by
  obtain ⟨hu, hv, ht₀, ht, hh⟩ := hp
  by_cases hr : r = 2
  · simp only [HasCap, step, pinch, rowCap, hr, ite_true, squareChart]
    exact ⟨by positivity, by positivity, square_relativeMinusCap ht₀ ht hh⟩
  · simp only [HasCap, step, pinch, rowCap, hr, ite_false, sidePinch, squareChart]
    let e := retentionParameter c
    let sign := sideSign r
    have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr hc₁) (by positivity)
    have he₁ : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).2 (by linarith)
    have hs : |sign| = 1 := by by_cases hs : r = 0 <;> simp [sign, sideSign, hs]
    have hsh : |sign * p.h| ≤ M := by simpa [abs_mul, hs] using hh
    have hM : 0 ≤ M := ht₀.trans ht
    have heM : e * M < 1 := (mul_le_of_le_one_left hM he₁.le).trans_lt hM₁
    have hV : 0 < 1 + e * (sign * p.h) := by
      linarith only [heM, mul_le_mul_of_nonneg_left (abs_le.mp hsh).1 he]
    have hU : 0 < 1 - e := sub_pos.mpr he₁
    have hD : 0 < 1 + e * p.t := by positivity
    have hPlusU : 0 < (1 - e) * p.u / (1 + e * p.t) := by positivity
    have hPlusV : 0 < (1 + e * (sign * p.h)) * p.v / (1 + e * p.t) := by positivity
    change HasCap (mobius e M ^ 2) (squareChart (sidePinch e sign p))
    refine ⟨by dsimp [squareChart, sidePinch]; positivity,
      by dsimp [squareChart, sidePinch]; positivity, ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := side_relativeMinusCap
      (U := (1 - e) * p.u / (1 + e * p.t))
      (V := (1 + e * (sign * p.h)) * p.v / (1 + e * p.t))
      he he₁.le ht₀ ht hsh hM₁
    have hs_sq : sign ^ 2 = 1 := by by_cases hs : r = 0 <;> norm_num [sign, sideSign, hs]
    dsimp [squareChart, sidePinch]
    rw [show (sign * mobius e (sign * p.h)) ^ 2 = mobius e (sign * p.h) ^ 2 by
      rw [mul_pow, hs_sq, one_mul]]
    refine ⟨h₀, h₁, ?_⟩
    simpa only [abs_mul, hs, one_mul] using h₂

private theorem mobius_boundary_identity (e M P K : ℚ)
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1)
    (hP : P = mobius e M) (hK : K = -mobius e (-M)) :
    (P - K) / (1 - P * K) = 2 * e / (1 + e ^ 2) := by
  have hem : e * M < 1 := calc
    e * M ≤ 1 * M := mul_le_mul_of_nonneg_right he1.le hM
    _ < 1 := by simpa using hM1
  have hminus : 1 - e * M ≠ 0 := ne_of_gt (sub_pos.mpr hem)
  have hplus : 1 + e * M ≠ 0 := by positivity
  have hnum : (P - K) * ((1 + e * M) * (1 - e * M)) =
      2 * e * (1 - M ^ 2) := by
    rw [hP, hK]
    unfold mobius
    simp only [mul_neg, ← sub_eq_add_neg]
    field_simp [hminus, hplus]
    ring
  have hden : (1 - P * K) * ((1 + e * M) * (1 - e * M)) =
      (1 + e ^ 2) * (1 - M ^ 2) := by
    rw [hP, hK]
    unfold mobius
    simp only [mul_neg, ← sub_eq_add_neg]
    field_simp [hminus, hplus]
    ring
  have hM2 : 0 < 1 - M ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hM1) (show 0 < 1 + M by positivity)]
  have hp : 0 < 1 + e ^ 2 := by positivity
  have hpk : 1 - P * K ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hden
    exact (mul_ne_zero hp.ne' hM2.ne') hden.symm
  apply (div_eq_div_iff hpk hp.ne').mpr
  have hscale : (1 + e * M) * (1 - e * M) ≠ 0 := mul_ne_zero hplus hminus
  apply mul_right_cancel₀ hscale
  calc
    (P - K) * (1 + e ^ 2) * ((1 + e * M) * (1 - e * M)) =
        ((P - K) * ((1 + e * M) * (1 - e * M))) * (1 + e ^ 2) := by ring
    _ = (2 * e * (1 - M ^ 2)) * (1 + e ^ 2) := by rw [hnum]
    _ = 2 * e * ((1 + e ^ 2) * (1 - M ^ 2)) := by ring
    _ = 2 * e * (1 - P * K) * ((1 + e * M) * (1 - e * M)) := by rw [← hden]; ring

private theorem endpoint_ratio_lt {m P K : ℚ}
    (hm1 : m < 1) (hmP : m ≤ P) (hKm : K < m) (hK2 : K ^ 2 ≤ 1)
    (hmK : 0 < 1 - m * K) (hPK : 0 < 1 - P * K)
    (hm3K : 0 < 1 - m ^ 3 * K) (hm2K : 0 < 1 + m ^ 2 * K) :
    (m ^ 2 - m * K) / (1 - m ^ 3 * K) < (P - K) / (1 - P * K) := by
  calc
    _ < (m - K) / (1 - m * K) := by
      apply (div_lt_div_iff₀ hm3K hmK).mpr
      have hgap := mul_pos (mul_pos (sub_pos.mpr hKm) (sub_pos.mpr hm1)) hm2K
      linarith only [show
        (m - K) * (1 - m ^ 3 * K) - (m ^ 2 - m * K) * (1 - m * K) =
          (m - K) * (1 - m) * (1 + m ^ 2 * K) by ring, hgap]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hmK hPK).mpr
      have hgap := mul_nonneg (sub_nonneg.mpr hmP) (sub_nonneg.mpr hK2)
      linarith only [show
        (P - K) * (1 - m * K) - (m - K) * (1 - P * K) =
          (P - m) * (1 - K ^ 2) by ring, hgap]

private theorem abs_mobius_neg_sq_le_mobius_mul (e M m : ℚ)
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1)
    (hm : 0 < m) (hmP : m ≤ mobius e M)
    (hKm : -mobius e (-M) < m) (hmK : -m ≤ -mobius e (-M)) :
    |mobius e (-(m ^ 2))| ≤ mobius e (m * (-mobius e (-M))) := by
  let P := mobius e M
  let K := -mobius e (-M)
  change |mobius e (-(m ^ 2))| ≤ mobius e (m * K)
  change m ≤ P at hmP
  change K < m at hKm
  change -m ≤ K at hmK
  have hdenP : 0 < 1 + e * M := by positivity
  have hP1 : P < 1 := by
    change (e + M) / (1 + e * M) < 1
    apply (div_lt_iff₀ hdenP).mpr
    nlinarith only [mul_pos (sub_pos.mpr he1) (sub_pos.mpr hM1)]
  have hm1 := hmP.trans_lt hP1
  have hKabs : |K| < 1 := abs_lt.mpr ⟨by linarith, hKm.trans hm1⟩
  have hK2 : K ^ 2 ≤ 1 := by
    rw [← sq_abs]
    calc
      |K| ^ 2 ≤ (1 : ℚ) ^ 2 := pow_le_pow_left₀ (abs_nonneg K) hKabs.le 2
      _ = 1 := one_pow 2
  have hprod {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) : |x * K| < 1 := by
    rw [abs_mul, abs_of_nonneg hx]
    calc
      x * |K| ≤ 1 * |K| := mul_le_mul_of_nonneg_right hx1.le (abs_nonneg K)
      _ < 1 := by simpa using hKabs
  have hprodP := hprod (hm.le.trans hmP) hP1
  have hprodm := hprod hm.le hm1
  have hprodm2 := hprod (pow_nonneg hm.le 2) (pow_lt_one₀ hm.le hm1 (by decide : 2 ≠ 0))
  have hprodm3 := hprod (pow_nonneg hm.le 3) (pow_lt_one₀ hm.le hm1 (by decide : 3 ≠ 0))
  have hPK := sub_pos.mpr (abs_lt.mp hprodP).2
  have hmKden := sub_pos.mpr (abs_lt.mp hprodm).2
  have hm3K := sub_pos.mpr (abs_lt.mp hprodm3).2
  have hm2K : 0 < 1 + m ^ 2 * K := by linarith only [(abs_lt.mp hprodm2).1]
  have hratio := endpoint_ratio_lt hm1 hmP hKm hK2 hmKden hPK hm3K hm2K
  rw [mobius_boundary_identity e M P K he he1 hM hM1 rfl rfl] at hratio
  have hD₁ : 0 < 1 + e * (m * K) := by
    have h := (abs_lt.mp hprodm).1
    nlinarith only [mul_pos he (show 0 < 1 + m * K by linarith only [h]), he1]
  have hD₂ : 0 < 1 + e * (-(m ^ 2)) := by
    have hm2 := pow_lt_one₀ hm.le hm1 (by decide : 2 ≠ 0)
    nlinarith only [mul_pos he (sub_pos.mpr hm2), he1]
  have hB : 0 < 1 + e ^ 2 := by positivity
  have hsum := (div_lt_div_iff₀ hm3K hB).mp hratio
  have hcross : -(e + -(m ^ 2)) * (1 + e * (m * K)) <
      (e + m * K) * (1 + e * (-(m ^ 2))) := by
    linarith only [hsum, show
      (e + m * K) * (1 + e * (-(m ^ 2))) +
          (e + -(m ^ 2)) * (1 + e * (m * K)) =
        2 * e * (1 - m ^ 3 * K) - (m ^ 2 - m * K) * (1 + e ^ 2) by ring]
  have hdifference :=
    mul_nonneg (mul_nonneg hm.le (show 0 ≤ K + m by linarith only [hmK]))
      (show 0 ≤ 1 - e ^ 2 by nlinarith only [mul_pos (sub_pos.mpr he1) (show 0 < 1 + e by positivity)])
  unfold mobius
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← neg_div]
    exact ((div_lt_div_iff₀ hD₁ hD₂).mpr (by linarith only [hcross])).le
  · apply (div_le_div_iff₀ hD₂ hD₁).mpr
    linarith only [hdifference, show
      (e + m * K) * (1 + e * (-(m ^ 2))) -
          (e + -(m ^ 2)) * (1 + e * (m * K)) =
        m * (K + m) * (1 - e ^ 2) by ring]


private theorem mobius_den_pos {e x : ℚ} (he : 0 ≤ e) (he1 : e < 1) (hx : -1 < x) :
    0 < 1 + e * x := by
  nlinarith only [mul_nonneg he (show 0 ≤ x + 1 by linarith only [hx]), he1]

private theorem mobius_strict_mono {e x y : ℚ} (he : 0 < e) (he1 : e < 1) (hx : -1 < x)
    (hxy : x < y) : mobius e x < mobius e y := by
  unfold mobius
  apply (div_lt_div_iff₀ (mobius_den_pos he.le he1 hx)
    (mobius_den_pos he.le he1 (hx.trans hxy))).mpr
  have hePos : 0 < 1 + e := by positivity
  have hSlope : 0 < 1 - e ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr he1) hePos]
  have h := mul_pos (sub_pos.mpr hxy) hSlope
  nlinarith only [h]

private theorem mobius_mono {e x y : ℚ} (he : 0 < e) (he1 : e < 1) (hx : -1 < x)
    (hxy : x ≤ y) : mobius e x ≤ mobius e y := by
  rcases hxy.lt_or_eq with h | rfl
  · exact (mobius_strict_mono he he1 hx h).le
  · exact le_rfl

/-- A cap on the first squared minus coordinate and an ordered factor enclosure
give the endpoint bound for the opposite-side row. -/
private theorem ordered_pair_le {e M m T X : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1)
    (hm : 0 < m) (hmP : m ≤ mobius e M)
    (hKm : -mobius e (-M) < m) (hmK : -m ≤ -mobius e (-M))
    (hT : 0 ≤ T) (hTm : T ≤ m ^ 2)
    (hXlo : m * mobius e (-M) ≤ X) (hXhi : X ≤ m ^ 2) :
    mobius e T * |mobius e (-X)| ≤ mobius e (m ^ 2) * mobius e (m * (-mobius e (-M))) := by
  have hP1 : mobius e M < 1 := by
    unfold mobius
    apply (div_lt_iff₀ (by positivity : 0 < 1 + e * M)).mpr
    nlinarith only [mul_pos (sub_pos.mpr he1) (sub_pos.mpr hM1)]
  have hm1 := hmP.trans_lt hP1
  have hm2 := pow_lt_one₀ hm.le hm1 (by decide : 2 ≠ 0)
  have hlo : -(m ^ 2) ≤ -X := neg_le_neg hXhi
  have hhi : -X ≤ m * (-mobius e (-M)) := by
    simpa only [mul_neg] using neg_le_neg hXlo
  have hmlo : -1 < -(m ^ 2) := by linarith only [hm2]
  have hphi1 := mobius_mono he he1 hmlo hlo
  have hphi2 := mobius_mono he he1 (hmlo.trans_le hlo) hhi
  have hEndpoint := abs_mobius_neg_sq_le_mobius_mul e M m he he1 hM hM1 hm hmP hKm hmK
  have hAbs : |mobius e (-X)| ≤ mobius e (m * (-mobius e (-M))) := by
    refine abs_le.mpr ⟨?_, hphi2⟩
    linarith only [hphi1, (abs_le.mp hEndpoint).1]
  have hPhiT : mobius e T ≤ mobius e (m ^ 2) :=
    mobius_mono he he1 (by linarith only [hT]) hTm
  apply mul_le_mul hPhiT hAbs (abs_nonneg _)
  unfold mobius
  positivity


/-- A negative lower endpoint selects the uniform radius. A positive lower
endpoint retains the actual larger side coordinate. -/
def firstRadius (e M A B : ℚ) : ℚ :=
  if mobius e (-M) ≤ 0 then mobius e M else max A B

private theorem ordered_pair_square_le {e M A B U V : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1)
    (hAlo : e ≤ A) (hAhi : A ≤ mobius e M)
    (hBlo : mobius e (-M) ≤ B) (hBhi : B ≤ mobius e M) :
    let L := mobius e (-M)
    let m := firstRadius e M A B
    mobius e ((A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)) * |mobius e (-(A * B))| ≤
      mobius e (m ^ 2) * mobius e (-(m * L)) := by
  have hA : 0 < A := he.trans_le hAlo
  let P := mobius e M
  let L := mobius e (-M)
  let m := firstRadius e M A B
  change A ≤ P at hAhi
  change L ≤ B at hBlo
  change B ≤ P at hBhi
  change _ ≤ mobius e (m ^ 2) * mobius e (-(m * L))
  have hLp : L ≤ e := by
    change mobius e (-M) ≤ e
    exact (mobius_mono he he1 (show -1 < -M by linarith only [hM1])
      (neg_nonpos.mpr hM)).trans_eq (by simp [mobius])
  have hsum : 0 < P + L := by
    have hM2 : 0 < 1 - M ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hM1) (show 0 < 1 + M by positivity)]
    have hminus := mobius_den_pos he.le he1 (show -1 < -M by linarith only [hM1])
    have hplus : 0 < 1 + e * M := by positivity
    change 0 < (e + M) / (1 + e * M) + (e + -M) / (1 + e * -M)
    rw [div_add_div _ _ hplus.ne' hminus.ne']
    apply div_pos _ (mul_pos hplus hminus)
    nlinarith only [mul_pos (show 0 < 2 * e by positivity) hM2]
  have hBounds : A ≤ m ∧ |B| ≤ m ∧ m ≤ P ∧ -L < m ∧ m * L ≤ A * B := by
    by_cases hL : L ≤ 0
    · have hmP : m = P := ite_eq_left hL
      rw [hmP]
      refine ⟨hAhi, abs_le.mpr ⟨by linarith only [hsum,hBlo], hBhi⟩, le_rfl,
        by linarith only [hsum], ?_⟩
      exact (mul_le_mul_of_nonpos_right hAhi hL).trans
        (mul_le_mul_of_nonneg_left hBlo hA.le)
    · have hmAB : m = max A B := ite_eq_right hL
      rw [hmAB]
      have hB : 0 < B := (lt_of_not_ge hL).trans_le hBlo
      refine ⟨le_max_left _ _, by simp [abs_of_pos hB],
        max_le hAhi hBhi, by linarith only [le_max_left A B, hA, hL], ?_⟩
      rcases le_total B A with hBA | hAB
      · rw [max_eq_left hBA]
        exact mul_le_mul_of_nonneg_left hBlo hA.le
      · rw [max_eq_right hAB, mul_comm B L]
        exact mul_le_mul_of_nonneg_right (hLp.trans hAlo) hB.le
  obtain ⟨hAm, hBm, hmP, hKm, hXlo⟩ := hBounds
  have hm := hA.trans_le hAm
  have hmK : -m ≤ -L := neg_le_neg (hLp.trans (hAlo.trans hAm))
  have hAsq := pow_le_pow_left₀ hA.le hAm 2
  have hBsq : B ^ 2 ≤ m ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg B) hBm 2
  have hDen : 0 < 1 + U ^ 2 + V ^ 2 := by positivity
  have hT : 0 ≤ (A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2) := by positivity
  have hTm : (A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2) ≤ m ^ 2 := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith only [hAsq, mul_le_mul_of_nonneg_right hBsq (sq_nonneg V),
      mul_nonneg (sq_nonneg m) (sq_nonneg U)]
  have hXhi : A * B ≤ m ^ 2 := calc
    A * B ≤ A * |B| := mul_le_mul_of_nonneg_left (le_abs_self _) hA.le
    _ ≤ m * m := mul_le_mul hAm hBm (abs_nonneg _) hm.le
    _ = _ := (pow_two m).symm
  simpa only [mul_neg] using
    ordered_pair_le he he1 hM hM1 hm hmP hKm hmK hT hTm hXlo hXhi

/-- The scalar relative-minus magnitude after the two ordered rows. -/
private def score (e A B U V : ℚ) : ℚ :=
  mobius e ((A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)) * |mobius e (-(A * B))|

/-- The rational scalar chart from the registered inlet reduction. -/
private def chartScores (e M : ℚ) : Set ℚ :=
  {s | ∃ A B U V : ℚ, e ≤ A ∧ A ≤ mobius e M ∧ mobius e (-M) ≤ B ∧ B ≤ mobius e M ∧
    0 < U ∧ 0 < V ∧ s = score e A B U V}

private theorem endpoint_range {e M : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1) :
    let P := mobius e M
    let L := mobius e (-M)
    e ≤ P ∧ P < 1 ∧ L ≤ e ∧ -P < L := by
  have hplus : 0 < 1 + e * M := by positivity
  have hminus : 0 < 1 + e * -M := by
    have hprod := mul_le_mul_of_nonneg_right he1.le hM
    linarith only [hprod, hM1]
  have hepos : 0 < 1 - e := sub_pos.mpr he1
  have hesq : 0 < 1 - e ^ 2 := by
    nlinarith only [mul_pos hepos (show 0 < 1 + e by positivity)]
  change e ≤ (e + M) / (1 + e * M) ∧ (e + M) / (1 + e * M) < 1 ∧
    (e + -M) / (1 + e * -M) ≤ e ∧
    -((e + M) / (1 + e * M)) < (e + -M) / (1 + e * -M)
  refine ⟨(le_div_iff₀ hplus).mpr ?_, (div_lt_iff₀ hplus).mpr ?_,
    (div_le_iff₀ hminus).mpr ?_, ?_⟩
  · nlinarith only [mul_nonneg hM hesq.le]
  · nlinarith only [mul_pos hepos (sub_pos.mpr hM1)]
  · nlinarith only [mul_nonneg hM hesq.le]
  · rw [← neg_div]
    apply (div_lt_div_iff₀ hplus hminus).mpr
    have hMsq : 0 < 1 - M ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hM1) (show 0 < 1 + M by positivity)]
    nlinarith only [mul_pos he hMsq]

/-- The endpoint deficit has a rational quadratic bound for a common positive plus coordinate. -/
private theorem endpoint_gap {e M r : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1) (hr : 0 < r) :
    let P := mobius e M
    let L := mobius e (-M)
    0 < mobius e (P ^ 2) * mobius e (-(P * L)) - score e P L r r ∧
    mobius e (P ^ 2) * mobius e (-(P * L)) - score e P L r r ≤ 2 * r ^ 2 := by
  let P := mobius e M
  let L := mobius e (-M)
  let T := (P ^ 2 + L ^ 2 * r ^ 2) / (1 + r ^ 2 + r ^ 2)
  obtain ⟨heP, hP1, hLe, hLlo⟩ := endpoint_range he he1 hM hM1
  change e ≤ P at heP
  change P < 1 at hP1
  change L ≤ e at hLe
  change -P < L at hLlo
  have hP : 0 < P := he.trans_le heP
  have hPsq : P ^ 2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hP1) (show 0 < 1 + P by positivity)]
  have hLsq : L ^ 2 ≤ P ^ 2 := by
    have hLabs : |L| ≤ P := abs_le.mpr ⟨hLlo.le, hLe.trans heP⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg L) hLabs 2
  have hslo : -e < -(P * L) := by
    have hPL := mul_le_mul_of_nonneg_left hLe hP.le
    have hPe := mul_lt_mul_of_pos_right hP1 he
    linarith only [hPL, hPe]
  have hshi : -(P * L) < 1 := by
    have hPL := mul_lt_mul_of_pos_left hLlo hP
    nlinarith only [hPL, hPsq]
  have hsden : 0 < 1 + e * -(P * L) := by
    have heSqLt : e ^ 2 < 1 := by
      nlinarith only [mul_pos (sub_pos.mpr he1) (show 0 < 1 + e by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hslo he, heSqLt]
  have hFpos : 0 < mobius e (-(P * L)) :=
    div_pos (by linarith only [hslo]) hsden
  have hFlt : mobius e (-(P * L)) < 1 := by
    unfold mobius
    apply (div_lt_iff₀ hsden).mpr
    nlinarith only [mul_pos (sub_pos.mpr he1) (sub_pos.mpr hshi)]
  have hrden : 0 < 1 + r ^ 2 + r ^ 2 := by positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hdiff :
      P ^ 2 - T = ((2 * P ^ 2 - L ^ 2) * r ^ 2) / (1 + r ^ 2 + r ^ 2) := by
    dsimp [T]
    field_simp [hrden.ne']
    ring
  have hdiffpos : 0 < P ^ 2 - T := by
    rw [hdiff]
    exact div_pos (mul_pos (by nlinarith only [hLsq, sq_pos_of_pos hP])
      (sq_pos_of_pos hr)) hrden
  have hdiffle : P ^ 2 - T ≤ 2 * r ^ 2 := by
    rw [hdiff]
    apply (div_le_iff₀ hrden).mpr
    have hnum : 2 * P ^ 2 - L ^ 2 ≤ 2 := by nlinarith only [hPsq, sq_nonneg L]
    nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg r), sq_nonneg (r ^ 2)]
  have hdenP : 0 < 1 + e * P ^ 2 := by positivity
  have hdenT : 0 < 1 + e * T := by positivity
  have hphi :
      mobius e (P ^ 2) - mobius e T =
        ((1 - e ^ 2) * (P ^ 2 - T)) / ((1 + e * P ^ 2) * (1 + e * T)) := by
    unfold mobius
    field_simp [hdenP.ne', hdenT.ne']
    ring
  have hphiPos : 0 < mobius e (P ^ 2) - mobius e T := by
    rw [hphi]
    exact div_pos
      (mul_pos (by nlinarith only [mul_pos (sub_pos.mpr he1) (show 0 < 1 + e by positivity)])
        hdiffpos) (mul_pos hdenP hdenT)
  have hphiLe : mobius e (P ^ 2) - mobius e T ≤ P ^ 2 - T := by
    rw [hphi]
    apply (div_le_iff₀ (mul_pos hdenP hdenT)).mpr
    have hprod : (1 : ℚ) ≤ (1 + e * P ^ 2) * (1 + e * T) := by
      nlinarith only [mul_nonneg he.le (sq_nonneg P), mul_nonneg he.le hT,
        mul_nonneg (mul_nonneg he.le (sq_nonneg P)) (mul_nonneg he.le hT)]
    have hfactor : 1 - e ^ 2 ≤ (1 + e * P ^ 2) * (1 + e * T) := by
      linarith only [sq_nonneg e, hprod]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hfactor hdiffpos.le
  change 0 < mobius e (P ^ 2) * mobius e (-(P * L)) - mobius e T * |mobius e (-(P * L))| ∧
    mobius e (P ^ 2) * mobius e (-(P * L)) - mobius e T * |mobius e (-(P * L))| ≤ 2 * r ^ 2
  rw [abs_of_pos hFpos, ← sub_mul]
  exact ⟨mul_pos hphiPos hFpos,
    (mul_le_of_le_one_right hphiPos.le hFlt.le).trans (hphiLe.trans hdiffle)⟩

/-- The sequence realizes the endpoint value to every positive rational tolerance. -/
private theorem endpoint_epsilon_sharp {e M ε : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1) (hε : 0 < ε) :
    let P := mobius e M
    let L := mobius e (-M)
    let bound := mobius e (P ^ 2) * mobius e (-(P * L))
    ∃ n : ℕ, 0 < n ∧
      score e P L (1 / (n : ℚ)) (1 / (n : ℚ)) ∈ chartScores e M ∧
      bound - ε < score e P L (1 / (n : ℚ)) (1 / (n : ℚ)) ∧
      score e P L (1 / (n : ℚ)) (1 / (n : ℚ)) < bound := by
  dsimp only
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 / ε))
  have hn1 : (1 : ℚ) < n := (le_max_left _ _).trans_lt hn
  have hnpos : (0 : ℚ) < n := by linarith only [hn1]
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hinv : 0 < (1 : ℚ) / n := by positivity
  have hnε : 2 < ε * (n : ℚ) := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
    simpa only [mul_comm] using h
  have hsq : (n : ℚ) ≤ (n : ℚ) ^ 2 := by
    nlinarith only [mul_nonneg hnpos.le (sub_nonneg.mpr hn1.le)]
  have herror : 2 * ((1 : ℚ) / n) ^ 2 < ε := by
    rw [div_pow, one_pow, mul_one_div]
    exact (div_lt_iff₀ (sq_pos_of_pos hnpos)).mpr
      (hnε.trans_le (mul_le_mul_of_nonneg_left hsq hε.le))
  obtain ⟨hlo, hhi⟩ := endpoint_gap he he1 hM hM1 hinv
  obtain ⟨heP, _, hLe, _⟩ := endpoint_range he he1 hM hM1
  refine ⟨n, hnNat, ⟨_, _, _, _, heP, le_rfl, le_rfl, hLe.trans heP, hinv, hinv, rfl⟩, ?_, ?_⟩
  · linarith only [hhi.trans_lt herror]
  · exact sub_pos.mp hlo

/-- For the nonpositive lower endpoint, the imported scalar bound and the
endpoint sequence identify the least upper bound of the whole rational chart. -/
private theorem endpoint_isLUB_of_nonpos {e M : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1) (hL : mobius e (-M) ≤ 0) :
    IsLUB (chartScores e M) (mobius e ((mobius e M) ^ 2) * mobius e (-(mobius e M * mobius e (-M)))) := by
  constructor
  · rintro s ⟨A, B, U, V, hAlo, hAhi, hBlo, hBhi, _, _, rfl⟩
    simpa only [score, firstRadius, ite_eq_left hL] using
      (ordered_pair_square_le (U := U) (V := V) he he1 hM hM1 hAlo hAhi hBlo hBhi)
  · intro b hb
    by_contra! h
    obtain ⟨_, _, hmem, hnear, _⟩ := endpoint_epsilon_sharp he he1 hM hM1 (sub_pos.mpr h)
    have hupper := hb hmem
    linarith only [hnear, hupper]

/-- The native parameter box suffices for monotonicity without calculus. -/
private theorem native_endpoint_mono {e L s t : ℚ} (heLo : 1 / 10 ≤ e) (heHi : e ≤ 11 / 100)
    (hL0 : 0 ≤ L) (hLe : L ≤ e) (hs : e ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 8) :
    mobius e (s ^ 2) * mobius e (-(s * L)) ≤ mobius e (t ^ 2) * mobius e (-(t * L)) := by
  have he : 0 < e := by linarith only [heLo]
  have hs0 := he.le.trans hs
  have ht0 := hs0.trans hst
  have hs8 := hst.trans ht
  have hL8 : L * t ≤ e / 8 := by
    have h := mul_le_mul hLe ht ht0 he.le
    linarith only [h]
  have hfs : 0 < 1 - e * s * L := by
    have hsl := mul_le_mul hs8 (hLe.trans heHi) hL0 (by norm_num : (0 : ℚ) ≤ 1/8)
    have h := mul_le_mul heHi hsl (mul_nonneg hs0 hL0) (by norm_num : (0 : ℚ) ≤ 11/100)
    nlinarith only [h]
  have hft : 0 < 1 - e * t * L := by
    have htl := mul_le_mul ht (hLe.trans heHi) hL0 (by norm_num : (0 : ℚ) ≤ 1/8)
    have h := mul_le_mul heHi htl (mul_nonneg ht0 hL0) (by norm_num : (0 : ℚ) ≤ 11/100)
    nlinarith only [h]
  have hTsq : t ^ 2 ≤ (1 / 8 : ℚ) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have hSsq : s ^ 2 ≤ (1 / 8 : ℚ) ^ 2 := pow_le_pow_left₀ hs0 hs8 2
  have hTfactor : 1 + e * t ^ 2 ≤ 101 / 100 := by
    linarith only [mul_le_mul heHi hTsq (sq_nonneg t) (by norm_num : (0 : ℚ) ≤ 11/100)]
  have hSfactor : e + s ^ 2 ≤ 6 / 5 * e := by linarith only [hSsq, heLo]
  have hTs : 2 * e ≤ s + t := by linarith only [hs, hst]
  have hF : 7 / 8 * e ≤ e - L * t := by linarith only [hL8]
  have hC : 99 / 100 ≤ 1 - e * L * s := by
    have hsl := mul_le_mul (hLe.trans heHi) hs8 hs0 (by norm_num : (0 : ℚ) ≤ 11/100)
    have h := mul_le_mul heHi hsl (mul_nonneg hL0 hs0) (by norm_num : (0 : ℚ) ≤ 11/100)
    nlinarith only [h]
  have hFirst := mul_le_mul (mul_le_mul hTs hF
      (by linarith only [hF, heLo]) (by positivity : 0 ≤ s + t)) hC
    (by linarith only [hC]) (mul_nonneg (add_nonneg hs0 ht0) (by linarith only [hF, heLo]))
  have hSecond := mul_le_mul (mul_le_mul hLe hSfactor (by positivity : 0 ≤ e + s ^ 2) he.le)
    hTfactor (by positivity : 0 ≤ 1 + e * t ^ 2) (by positivity : 0 ≤ e * (6 / 5 * e))
  have hCross : 0 ≤ (s+t)*(e-L*t)*(1-e*L*s)-L*(e+s^2)*(1+e*t^2) := by
    nlinarith only [hFirst, hSecond, sq_nonneg e]
  have hCross' := mul_nonneg (sub_nonneg.mpr hst)
    (mul_nonneg (show 0 ≤ 1 - e ^ 2 by
      nlinarith only [heHi, mul_nonneg (show 0 ≤ 1-e by linarith only [heHi])
        (show 0 ≤ 1+e by positivity)]) hCross)
  unfold mobius
  simp only [mul_neg, ← sub_eq_add_neg, div_mul_div_comm]
  have hDs : 0 < (1 + e * s ^ 2) * (1 - e * (s * L)) :=
    mul_pos (by positivity) (by simpa only [mul_assoc] using hfs)
  have hDt : 0 < (1 + e * t ^ 2) * (1 - e * (t * L)) :=
    mul_pos (by positivity) (by simpa only [mul_assoc] using hft)
  apply (div_le_div_iff₀ hDs hDt).mpr
  linarith only [hCross', show
    (e+t^2)*(e-t*L)*((1+e*s^2)*(1-e*(s*L))) -
      (e+s^2)*(e-s*L)*((1+e*t^2)*(1-e*(t*L))) =
    (t-s)*((1-e^2)*((s+t)*(e-L*t)*(1-e*L*s)-L*(e+s^2)*(1+e*t^2))) by ring]

/-- The right endpoint is the rational least upper bound on the native box. -/
private theorem endpoint_isLUB_of_native_box {e M : ℚ}
    (heLo : 1 / 10 ≤ e) (heHi : e ≤ 11 / 100) (hM : 0 ≤ M) (hM1 : M < 1)
    (hL : 0 ≤ mobius e (-M)) (hP : mobius e M ≤ 1 / 8) :
    IsLUB (chartScores e M) (mobius e ((mobius e M) ^ 2) * mobius e (-(mobius e M * mobius e (-M)))) := by
  have he : 0 < e := by linarith only [heLo]
  have he1 : e < 1 := by linarith only [heHi]
  rcases hL.eq_or_lt with hzero | hpos
  · exact endpoint_isLUB_of_nonpos he he1 hM hM1 hzero.ge
  have hLe : mobius e (-M) ≤ e := by
    unfold mobius
    have hd : 0 < 1 + e * -M := by
      have hm := mul_lt_mul_of_pos_right hM1 he
      linarith only [hm, he1]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg hM (show 0 ≤ 1-e^2 by
      nlinarith only [heHi, mul_nonneg (show 0 ≤ 1-e by linarith only [heHi])
        (show 0 ≤ 1+e by positivity)])]
  constructor
  · rintro s ⟨A, B, U, V, hAlo, hAhi, hBlo, hBhi, _, _, rfl⟩
    have h := (ordered_pair_square_le (U := U) (V := V) he he1 hM hM1 hAlo hAhi hBlo hBhi)
    simp only [firstRadius, ite_eq_right (not_le.mpr hpos)] at h
    exact h.trans (native_endpoint_mono heLo heHi hL hLe (hAlo.trans (le_max_left _ _))
      (max_le hAhi hBhi) hP)
  · intro b hb
    by_contra! h
    obtain ⟨_, _, hmem, hnear, _⟩ := endpoint_epsilon_sharp he he1 hM hM1 (sub_pos.mpr h)
    have hupper := hb hmem
    linarith only [hnear, hupper]

/-- The exact threshold parameter interval satisfies the separate native box assumptions. -/
private theorem threshold_isLUB_rat {e : ℚ}
    (heLo : 46767 / 453233 ≤ e) (heHi : e ≤ 3743 / 36257) :
    let M : ℚ := 137 / 10000
    IsLUB (chartScores e M) (mobius e (mobius e M ^ 2) * mobius e (-(mobius e M * mobius e (-M)))) := by
  let M : ℚ := 137 / 10000
  have hlo : 1 / 10 ≤ e := (by norm_num : (1 : ℚ) / 10 ≤ 46767 / 453233).trans heLo
  have hhi : e ≤ 11 / 100 := heHi.trans (by norm_num)
  have hM : 0 ≤ M := by norm_num [M]
  have hE : 0 ≤ e := (by norm_num : (0 : ℚ) ≤ 1 / 10).trans hlo
  have hLower : 0 ≤ mobius e (-M) := by
    unfold mobius
    apply div_nonneg
    · have h := (by norm_num [M] : M ≤ (1 : ℚ) / 10).trans hlo
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_right hhi hM
      norm_num [M] at h ⊢
      linarith only [h]
  have hUpper : mobius e M ≤ 1 / 8 := by
    unfold mobius
    apply (div_le_iff₀ (by positivity : 0 < 1 + e * M)).mpr
    have hP := mul_nonneg hE hM
    norm_num [M] at heHi hP ⊢
    linarith only [heHi,hP]
  exact endpoint_isLUB_of_native_box hlo hhi hM (by norm_num [M]) hLower hUpper

/-- Square a payload and divide the result by its trace. -/
def normalizedSquare (Y : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  ((Y * Y).trace)⁻¹ • (Y * Y)

structure Coefficients where
  w : ℚ
  x : ℚ
  a : ℚ
  b : ℚ
  z : ℚ

namespace Coefficients

/-- The Pell payload in the frozen matrix square, with arbitrary common scale. -/
def payload (p : Coefficients) : Matrix (Fin 4) (Fin 4) ℚ :=
  p.w • 1 + p.x • (square 2 0 + square 2 1) + p.a • square 0 2 -
    p.b • square 1 2 + p.z • square 2 2

def chart (p : Coefficients) : Chart :=
  ⟨2 * p.x / (p.w + p.z), (p.a + p.b) / (p.w + p.z),
    (p.w - p.z) / (p.w + p.z), (p.a - p.b) / (p.a + p.b)⟩

private def pinch (c : ℚ) (r : Fin 3) (p : Coefficients) : Coefficients :=
  ⟨p.w, if r = 2 then p.x else c * p.x, if r = 0 then p.a else c * p.a,
    if r = 1 then p.b else c * p.b, if r = 2 then p.z else c * p.z⟩

private def squared (p : Coefficients) : Coefficients :=
  ⟨p.w ^ 2 + 2 * p.x ^ 2 + p.a ^ 2 + p.b ^ 2 + p.z ^ 2, 2 * (p.w + p.z) * p.x,
    2 * (p.w * p.a + p.z * p.b), 2 * (p.w * p.b + p.z * p.a),
    2 * (p.w * p.z + p.x ^ 2 + p.a * p.b)⟩

private def scale (s : ℚ) (p : Coefficients) : Coefficients :=
  ⟨s * p.w, s * p.x, s * p.a, s * p.b, s * p.z⟩

/-- The coefficients after one comoving pinch and trace-normalized square. -/
def step (c : ℚ) (r : Fin 3) (p : Coefficients) : Coefficients :=
  let q := (p.pinch c r).squared
  q.scale (4 * q.w)⁻¹

set_option maxHeartbeats 2000000 in
-- Expanding the three pinches into matrix entries requires repeated ring normalization.
private theorem frameDephase_payload (c : ℚ) (r : Fin 3) (p : Coefficients) :
    frameDephase c r p.payload = (p.pinch c r).payload := by
  rw [frameDephase_eq]
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [frameProj, payload, pinch, square, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.one_apply] <;> ring

set_option maxHeartbeats 2000000 in
-- The entrywise matrix square normalizes a polynomial in each of the sixteen entries.
private theorem payload_sq (p : Coefficients) : p.payload * p.payload = p.squared.payload := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [payload, squared, square, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem smul_payload (s : ℚ) (p : Coefficients) :
    s • p.payload = (p.scale s).payload := by
  simp only [payload, scale, smul_add, smul_sub, smul_smul]

private theorem trace_payload (p : Coefficients) : p.payload.trace = 4 * p.w := by
  simp [payload, Matrix.trace, square, Fin.sum_univ_four]
  ring

private theorem normalizedSquare_frameDephase_payload (c : ℚ) (r : Fin 3) (p : Coefficients) :
    normalizedSquare (frameDephase c r p.payload) = (p.step c r).payload := by
  rw [frameDephase_payload, normalizedSquare, payload_sq, trace_payload, smul_payload]
  rfl

private theorem chart_scale {s : ℚ} (p : Coefficients) (hs : s ≠ 0) :
    (p.scale s).chart = p.chart := by
  simp only [chart, scale, ← mul_add, ← mul_sub, show 2 * (s * p.x) = s * (2 * p.x) by ring]
  simp only [mul_div_mul_left _ _ hs]

private theorem chart_squared {p : Coefficients} (hP : 0 < p.w + p.z)
    (hS : 0 < p.a + p.b) :
    p.squared.chart = PellRelativeMinusCap.squareChart p.chart := by
  have hPlus : p.squared.w + p.squared.z = (p.w + p.z) ^ 2 + (2 * p.x) ^ 2 + (p.a + p.b) ^ 2 := by
    simp only [squared]
    ring
  have hMinus : p.squared.w - p.squared.z = (p.w - p.z) ^ 2 + (p.a - p.b) ^ 2 := by
    simp only [squared]
    ring
  have hSum : p.squared.a + p.squared.b = 2 * (p.w + p.z) * (p.a + p.b) := by
    simp only [squared]
    ring
  have hDiff : p.squared.a - p.squared.b = 2 * (p.w - p.z) * (p.a - p.b) := by
    simp only [squared]
    ring
  have hN : 0 < 1 + (2 * p.x / (p.w + p.z)) ^ 2 + ((p.a + p.b) / (p.w + p.z)) ^ 2 :=
    by positivity
  have hPlusPos : 0 < (p.w + p.z) ^ 2 + (2 * p.x) ^ 2 + (p.a + p.b) ^ 2 := by positivity
  unfold chart PellRelativeMinusCap.squareChart
  rw [hPlus, hMinus, hSum, hDiff]
  congr 1 <;> simp only [squared] <;>
    field_simp [hP.ne', hS.ne', hN.ne', hPlusPos.ne']

private theorem chart_pinch {c : ℚ} (r : Fin 3) {p : Coefficients}
    (hc : 0 < c) (hw : 0 < p.w) (hz : 0 ≤ p.z) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.pinch c r).chart = PellRelativeMinusCap.pinch c r p.chart := by
  have hC : 0 < 1 + c := by positivity
  have hP : 0 < p.w + p.z := by positivity
  have hPc : 0 < p.w + c * p.z := by positivity
  have hS : 0 < p.a + p.b := by positivity
  have hS₀ : 0 < p.a + c * p.b := by positivity
  have hS₁ : 0 < c * p.a + p.b := by positivity
  have hD : 1 + (1 - c) / (1 + c) * ((p.w - p.z) / (p.w + p.z)) =
      2 * (p.w + c * p.z) / ((1 + c) * (p.w + p.z)) := by
    field_simp [hC.ne', hP.ne']
    ring
  have hG₀ : 1 + (1 - c) / (1 + c) * ((p.a - p.b) / (p.a + p.b)) =
      2 * (p.a + c * p.b) / ((1 + c) * (p.a + p.b)) := by
    field_simp [hC.ne', hS.ne']
    ring
  have hG₁ : 1 + (1 - c) / (1 + c) * (-((p.a - p.b) / (p.a + p.b))) =
      2 * (c * p.a + p.b) / ((1 + c) * (p.a + p.b)) := by
    field_simp [hC.ne', hS.ne']
    ring
  have hRows : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
  rcases hRows with rfl | rfl | rfl <;>
    simp only [pinch, chart, PellRelativeMinusCap.pinch, PellRelativeMinusCap.sidePinch,
      PellRelativeMinusCap.sideSign, PellRelativeMinusCap.retentionParameter,
      PellRelativeMinusCap.mobius, Fin.reduceEq, ite_true, ite_false, one_mul, neg_one_mul]
  · simp only [hD, hG₀]
    congr 1 <;> field_simp [hC.ne', hP.ne', hPc.ne', hS.ne', hS₀.ne'] <;> ring
  · simp only [hD, hG₁]
    congr 1 <;> field_simp [hC.ne', hP.ne', hPc.ne', hS.ne', hS₁.ne'] <;> ring
  · rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hc.ne']
    simp only [mul_div_assoc]

/-- The frozen coefficient step induces the exact projective map in the positive chart. -/
private theorem step_chart {c : ℚ} (r : Fin 3) {p : Coefficients}
    (hc : 0 < c) (hw : 0 < p.w) (hz : 0 ≤ p.z) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.step c r).chart = PellRelativeMinusCap.step c r p.chart := by
  have hP : 0 < (p.pinch c r).w + (p.pinch c r).z := by
    unfold pinch
    split <;> positivity
  have hS : 0 < (p.pinch c r).a + (p.pinch c r).b := by
    unfold pinch
    split <;> split <;> positivity
  have hTrace : 0 < 4 * (p.pinch c r).squared.w := by
    dsimp [squared, pinch]
    positivity
  unfold step PellRelativeMinusCap.step
  rw [chart_scale _ (inv_ne_zero hTrace.ne'), chart_squared hP hS, chart_pinch r hc hw hz ha hb]

private theorem step_zero_positive {c : ℚ} {p : Coefficients}
    (hc : 0 < c) (hw : 0 < p.w) (hx : 0 < p.x) (ha : 0 < p.a)
    (hb : 0 < p.b) (hz : 0 ≤ p.z) :
    0 < (p.step c 0).w ∧ 0 ≤ (p.step c 0).z ∧
      0 < (p.step c 0).a ∧ 0 < (p.step c 0).b := by
  norm_num [step, pinch, squared, scale]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- The opposite side rows preserve the correlation between the first
pinched minus coordinates. The resulting bound uses a shared retention. -/
theorem ordered_side_pair_bound {c M : ℚ} {p : Coefficients}
    (hc : 0 < c) (hc1 : c < 1) (hM1 : M < 1)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap M p.chart) :
    let e := retentionParameter c
    let L := mobius e (-M)
    let A := mobius e p.chart.t
    let B := mobius e p.chart.h
    let m := firstRadius e M A B
    let q := (p.step c 0).step c 1
    normalizedSquare (frameDephase c 1 (normalizedSquare (frameDephase c 0 p.payload))) =
        q.payload ∧ |q.chart.h| ≤ mobius e (m ^ 2) * mobius e (-(m * L)) := by
  let e := retentionParameter c
  let A := mobius e p.chart.t
  let B := mobius e p.chart.h
  let U := (1 - e) * p.chart.u / (1 + e * p.chart.t)
  let V := (1 + e * p.chart.h) * p.chart.v / (1 + e * p.chart.t)
  let T := (A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
  have hPlus : 0 < p.w + p.z := by positivity
  have hx : 0 < p.x := by
    have h := (div_pos_iff_of_pos_right hPlus).mp hp.1
    change 0 < 2 * p.x at h
    linarith only [h]
  have hSum : 0 < p.a + p.b := (div_pos_iff_of_pos_right hPlus).mp hp.2.1
  have hRel : |(p.a - p.b) / (p.a + p.b)| < 1 := hp.2.2.2.2.trans_lt hM1
  have ha : 0 < p.a := by
    have h := (lt_div_iff₀ hSum).mp (abs_lt.mp hRel).1
    linarith only [h]
  have hb : 0 < p.b := by
    have h := (div_lt_iff₀ hSum).mp (abs_lt.mp hRel).2
    linarith only [h]
  obtain ⟨hw1, hz1, ha1, hb1⟩ := step_zero_positive hc hw hx ha hb hz
  refine ⟨?_, ?_⟩
  · rw [normalizedSquare_frameDephase_payload c 0 p,
      normalizedSquare_frameDephase_payload c 1 (p.step c 0)]
  · rw [step_chart 1 hc hw1 hz1 ha1 hb1, step_chart 0 hc hw hz ha hb]
    have ht0 := hp.2.2.1
    have htM := hp.2.2.2.1
    have hh := abs_le.mp hp.2.2.2.2
    have hM := ht0.trans htM
    have he : 0 < e := div_pos (sub_pos.mpr hc1) (by positivity)
    have he1 : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).mpr (by linarith only [hc])
    have hlo : -1 < -M := by linarith only [hM1]
    have hAlo : e ≤ A := by
      calc
        e = mobius e 0 := by simp [mobius]
        _ ≤ A := mobius_mono he he1 (by decide) ht0
    have hAhi : A ≤ mobius e M :=
      mobius_mono he he1 (by linarith only [ht0]) htM
    have hBlo : mobius e (-M) ≤ B := mobius_mono he he1 hlo hh.1
    have hBhi : B ≤ mobius e M := mobius_mono he he1 (hlo.trans_le hh.1) hh.2
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hPositive : 0 ≤ mobius e T := by unfold mobius; positivity
    have hMap : (PellRelativeMinusCap.step c 1 (PellRelativeMinusCap.step c 0 p.chart)).h =
        -(mobius e T * mobius e (-(A * B))) := by
      norm_num [PellRelativeMinusCap.step, PellRelativeMinusCap.pinch,
        sidePinch, sideSign, squareChart, e, A, B, U, V, T]
    rw [hMap, abs_neg, abs_mul, abs_of_nonneg hPositive]
    exact ordered_pair_square_le (U := U) (V := V) he he1 hM hM1 hAlo hAhi hBlo hBhi


private def endpointInlet (e M r : ℚ) : Coefficients :=
  let u := (1 + e * M) * r / (1 - e)
  let v := (1 + e * M) * r / (1 - e * M)
  ⟨(1 + M) / 2, u / 2, v * (1 - M) / 2, v * (1 + M) / 2, (1 - M) / 2⟩

private theorem endpointInlet_chart {e M r : ℚ}
    (he : 0 < e) (he1 : e < 1) (hM : 0 ≤ M) (hM1 : M < 1) (hr : 0 < r) :
    let p := endpointInlet e M r
    0 < p.w ∧ 0 ≤ p.z ∧ 0 < p.x ∧ 0 < p.a ∧ 0 < p.b ∧
      p.chart = ⟨(1 + e * M) * r / (1 - e), (1 + e * M) * r / (1 - e * M), M, -M⟩ := by
  let u := (1 + e * M) * r / (1 - e)
  let v := (1 + e * M) * r / (1 - e * M)
  have hE := sub_pos.mpr he1
  have hM' := sub_pos.mpr hM1
  have heM : 0 < 1 - e * M := by
    have h := mul_le_mul_of_nonneg_right he1.le hM
    linarith only [h,hM1]
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  change 0 < (1+M)/2 ∧ 0 ≤ (1-M)/2 ∧ 0 < u/2 ∧
     0 < v*(1-M)/2 ∧ 0 < v*(1+M)/2 ∧ (endpointInlet e M r).chart = ⟨u,v,M,-M⟩
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  have hwz : (1+M)/2+(1-M)/2 = 1 := by ring
  have hab : v*(1-M)/2+v*(1+M)/2 = v := by ring
  have hdif : v*(1-M)/2-v*(1+M)/2 = -M*v := by ring
  have ht : (1+M)/2-(1-M)/2 = M := by ring
  change Chart.mk ((2*(u/2))/((1+M)/2+(1-M)/2))
    ((v*(1-M)/2+v*(1+M)/2)/((1+M)/2+(1-M)/2))
    (((1+M)/2-(1-M)/2)/((1+M)/2+(1-M)/2))
    ((v*(1-M)/2-v*(1+M)/2)/(v*(1-M)/2+v*(1+M)/2)) = _
  rw [hwz, hab, hdif, ht]
  simp only [div_one]
  congr 1 <;> field_simp [hv.ne']

/-- Every positive rational sequence parameter gives an admissible endpoint
witness for the actual two coefficient updates. -/
theorem ordered_side_pair_endpoint_witness {c M r : ℚ}
    (hc : 0 < c) (hc1 : c < 1) (hM : 0 ≤ M) (hM1 : M < 1) (hr : 0 < r) :
    let e := retentionParameter c
    let P := mobius e M
    let L := mobius e (-M)
    let T := (P ^ 2 + L ^ 2 * r ^ 2) / (1 + r ^ 2 + r ^ 2)
    ∃ p : Coefficients, 0 < p.w ∧ 0 ≤ p.z ∧ HasCap M p.chart ∧
      |((p.step c 0).step c 1).chart.h| = mobius e T * |mobius e (-(P * L))| := by
  let e := retentionParameter c
  let p := endpointInlet e M r
  let u := (1 + e * M) * r / (1 - e)
  let v := (1 + e * M) * r / (1 - e * M)
  let P := mobius e M
  let L := mobius e (-M)
  let T := (P ^ 2 + L ^ 2 * r ^ 2) / (1 + r ^ 2 + r ^ 2)
  have he : 0 < e := div_pos (sub_pos.mpr hc1) (by positivity)
  have he1 : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).mpr (by linarith only [hc])
  have hEM : 0 < 1 - e * M := by
    linarith only [mul_le_mul_of_nonneg_right he1.le hM,hM1]
  have hD : 0 < 1 + e * M := by positivity
  have hU : 0 < u := by dsimp [u]; positivity
  have hV : 0 < v := by dsimp [v]; positivity
  obtain ⟨hw,hz,hx,ha,hb,hChart⟩ := endpointInlet_chart he he1 hM hM1 hr
  have hChart' : p.chart = ⟨u,v,M,-M⟩ := hChart
  have hp : HasCap M p.chart := by
    rw [hChart']
    exact ⟨hU,hV,hM,le_rfl,by simp [abs_of_nonneg hM]⟩
  refine ⟨p,hw,hz,hp,?_⟩
  obtain ⟨hw1,hz1,ha1,hb1⟩ := step_zero_positive hc hw hx ha hb hz
  have hPinch : sidePinch e 1 p.chart = ⟨r,r,P,L⟩ := by
    rw [hChart']
    simp only [sidePinch, one_mul, P, L]
    have hDen : 1 + e * -M ≠ 0 := by
      convert hEM.ne' using 1
      ring
    congr 1
    · dsimp [u]; field_simp [hD.ne', (sub_pos.mpr he1).ne']
    · dsimp [v]; simp only [mul_neg, ← sub_eq_add_neg]
      field_simp [hD.ne', hEM.ne']
  have hFirst : PellRelativeMinusCap.step c 0 p.chart = squareChart ⟨r,r,P,L⟩ := by
    simp only [PellRelativeMinusCap.step, PellRelativeMinusCap.pinch, sideSign, Fin.reduceEq,
      ite_false, ite_true, ← show e = retentionParameter c by rfl]
    rw [hPinch]
  have hNonneg : 0 ≤ mobius e T := by unfold mobius T; positivity
  rw [step_chart 1 hc hw1 hz1 ha1 hb1, step_chart 0 hc hw hz ha hb, hFirst]
  have hMap : (PellRelativeMinusCap.step c 1 (squareChart ⟨r,r,P,L⟩)).h =
      -(mobius e T * mobius e (-(P*L))) := by
    norm_num [PellRelativeMinusCap.step, PellRelativeMinusCap.pinch, squareChart,
      sidePinch, sideSign, e, P, L, T]
  rw [hMap, abs_neg, abs_mul, abs_of_nonneg hNonneg]


/-- The set of scores from actual admissible rational coefficients. -/
def orderedSidePairScores (c M : ℚ) : Set ℚ :=
  {s | ∃ p : Coefficients, 0 < p.w ∧ 0 ≤ p.z ∧ HasCap M p.chart ∧
    s = |((p.step c 0).step c 1).chart.h|}

private theorem ordered_side_pair_chart_mem {c M : ℚ} {p : Coefficients}
    (hc : 0 < c) (hc1 : c < 1) (hM1 : M < 1)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap M p.chart) :
    |((p.step c 0).step c 1).chart.h| ∈ chartScores (retentionParameter c) M := by
  let e := retentionParameter c
  let A := mobius e p.chart.t
  let B := mobius e p.chart.h
  let U := (1 - e) * p.chart.u / (1 + e * p.chart.t)
  let V := (1 + e * p.chart.h) * p.chart.v / (1 + e * p.chart.t)
  let T := (A ^ 2 + B ^ 2 * V ^ 2) / (1 + U ^ 2 + V ^ 2)
  have hPlus : 0 < p.w + p.z := by positivity
  have hx : 0 < p.x := by
    have h := (div_pos_iff_of_pos_right hPlus).mp hp.1
    change 0 < 2 * p.x at h
    linarith only [h]
  have hSum : 0 < p.a + p.b := (div_pos_iff_of_pos_right hPlus).mp hp.2.1
  have hRel : |(p.a - p.b) / (p.a + p.b)| < 1 := hp.2.2.2.2.trans_lt hM1
  have ha : 0 < p.a := by
    have h := (lt_div_iff₀ hSum).mp (abs_lt.mp hRel).1
    linarith only [h]
  have hb : 0 < p.b := by
    have h := (div_lt_iff₀ hSum).mp (abs_lt.mp hRel).2
    linarith only [h]
  obtain ⟨hw1, hz1, ha1, hb1⟩ := step_zero_positive hc hw hx ha hb hz
  have ht0 := hp.2.2.1
  have htM := hp.2.2.2.1
  have hh := abs_le.mp hp.2.2.2.2
  have he : 0 < e := div_pos (sub_pos.mpr hc1) (by positivity)
  have he1 : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).mpr (by linarith only [hc])
  have hlo : -1 < -M := by linarith only [hM1]
  have hAlo : e ≤ A := by
    calc
      e = mobius e 0 := by simp [mobius]
      _ ≤ A := mobius_mono he he1 (by decide) ht0
  have hAhi : A ≤ mobius e M := mobius_mono he he1 (by linarith only [ht0]) htM
  have hBlo : mobius e (-M) ≤ B := mobius_mono he he1 hlo hh.1
  have hBhi : B ≤ mobius e M := mobius_mono he he1 (hlo.trans_le hh.1) hh.2
  have hD : 0 < 1 + e * p.chart.t := by positivity
  have hH := mobius_den_pos he.le he1 (hlo.trans_le hh.1)
  have hU : 0 < U := div_pos (mul_pos (sub_pos.mpr he1) hp.1) hD
  have hV : 0 < V := div_pos (mul_pos hH hp.2.1) hD
  refine ⟨A,B,U,V,hAlo,hAhi,hBlo,hBhi,hU,hV,?_⟩
  change |((p.step c 0).step c 1).chart.h| = mobius e T * |mobius e (-(A * B))|
  rw [step_chart 1 hc hw1 hz1 ha1 hb1, step_chart 0 hc hw hz ha hb]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPositive : 0 ≤ mobius e T := by unfold mobius; positivity
  have hMap : (PellRelativeMinusCap.step c 1 (PellRelativeMinusCap.step c 0 p.chart)).h =
      -(mobius e T * mobius e (-(A * B))) := by
    norm_num [PellRelativeMinusCap.step, PellRelativeMinusCap.pinch,
      sidePinch, sideSign, squareChart, e, A, B, U, V, T]
  rw [hMap, abs_neg, abs_mul, abs_of_nonneg hPositive]

/-- The sharp threshold-native cap is a real least upper bound over actual
admissible rational coefficients under the shared retention. -/
theorem ordered_side_pair_threshold_isLUB {c : ℚ}
    (hc : 0 < c) (hc1 : c < 1)
    (heLo : 46767 / 453233 ≤ retentionParameter c)
    (heHi : retentionParameter c ≤ 3743 / 36257) :
    let e := retentionParameter c
    let M : ℚ := 137 / 10000
    let P := mobius e M
    let L := mobius e (-M)
    IsLUB ((fun s : ℚ => (s : ℝ)) '' orderedSidePairScores c M)
      ((mobius e (P ^ 2) * mobius e (-(P * L)) : ℚ) : ℝ) := by
  let e := retentionParameter c
  let M : ℚ := 137 / 10000
  let P := mobius e M
  let L := mobius e (-M)
  let bound := mobius e (P ^ 2) * mobius e (-(P * L))
  have he : 0 < e := div_pos (sub_pos.mpr hc1) (by positivity)
  have he1 : e < 1 := (div_lt_one (show 0 < 1 + c by positivity)).mpr (by linarith only [hc])
  have hM : 0 ≤ M := by norm_num [M]
  have hM1 : M < 1 := by norm_num [M]
  have hRat := threshold_isLUB_rat heLo heHi
  change IsLUB (chartScores e M) bound at hRat
  change IsLUB ((fun s : ℚ => (s : ℝ)) '' orderedSidePairScores c M) (bound : ℝ)
  constructor
  · rintro x ⟨q,⟨p,hw,hz,hcap,rfl⟩,rfl⟩
    have hm := ordered_side_pair_chart_mem hc hc1 hM1 hw hz hcap
    have hq := hRat.1 hm
    change ((|((p.step c 0).step c 1).chart.h| : ℚ) : ℝ) ≤ (bound : ℝ)
    exact_mod_cast hq
  · intro b hb
    by_contra! hlt
    obtain ⟨q,hbq,hqb⟩ := exists_rat_btwn hlt
    have hq : q < bound := by exact_mod_cast hqb
    obtain ⟨n,hn,_,hnear,_⟩ :=
      endpoint_epsilon_sharp he he1 hM hM1 (sub_pos.mpr hq)
    let r : ℚ := 1 / (n : ℚ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨p,hw,hz,hcap,hs⟩ := ordered_side_pair_endpoint_witness hc hc1 hM hM1 hr
    change |((p.step c 0).step c 1).chart.h| = score e P L r r at hs
    change bound - (bound - q) < score e P L r r at hnear
    have h' : q < |((p.step c 0).step c 1).chart.h| := by
      rw [hs]
      linarith only [hnear]
    have hc' : (q : ℝ) < ((|((p.step c 0).step c 1).chart.h| : ℚ) : ℝ) := by exact_mod_cast h'
    have hb' : ((|((p.step c 0).step c 1).chart.h| : ℚ) : ℝ) ≤ b :=
      hb ⟨_, ⟨p,hw,hz,hcap,rfl⟩,rfl⟩
    exact (hbq.trans hc').not_ge hb'

end Coefficients

/-- The row-dependent cap holds on the coefficients representing the actual
normalized matrix step. The input cap supplies positivity of both side coefficients. -/
theorem frameDephase_normalizedSquare_relativeMinusCap (r : Fin 3) {c M : ℚ}
    {p : Coefficients} (hc : 0 < c) (hc₁ : c ≤ 1) (hM : M < 1)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap M p.chart) :
    normalizedSquare (frameDephase c r p.payload) = (p.step c r).payload ∧
      HasCap (rowCap c r M) (p.step c r).chart := by
  have hP : 0 < p.w + p.z := by positivity
  have hS : 0 < p.a + p.b := (div_pos_iff_of_pos_right hP).mp hp.2.1
  have hRel : |(p.a - p.b) / (p.a + p.b)| < 1 := hp.2.2.2.2.trans_lt hM
  have ha : 0 < p.a := by
    have h := (lt_div_iff₀ hS).mp (abs_lt.mp hRel).1
    linarith only [h]
  have hb : 0 < p.b := by
    have h := (div_lt_iff₀ hS).mp (abs_lt.mp hRel).2
    linarith only [h]
  refine ⟨Coefficients.normalizedSquare_frameDephase_payload c r p, ?_⟩
  rw [Coefficients.step_chart r hc hw hz ha hb]
  exact PellRelativeMinusCap.step_relativeMinusCap r hc hc₁ hM hp


end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
