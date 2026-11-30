/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One calibrated scalar product separates equal bilateral Hurwitz addresses with a sharp gap. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

noncomputable section
open scoped Quaternion
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

namespace D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation

/-- The first calibrated unit input in real quaternion coordinates. -/
def directInput : ℍ[ℝ] := ⟨2/9,-6/9,-5/9,-4/9⟩

/-- The second calibrated unit input in real quaternion coordinates. -/
def brokenInput : ℍ[ℝ] := ⟨5/9,6/9,-2/9,-4/9⟩

/-- The Euclidean scalar product of the four real quaternion coordinates. -/
def dot (q r : ℍ[ℝ]) : ℝ := q.re*r.re + q.imI*r.imI + q.imJ*r.imJ + q.imK*r.imK

/-- Apply the two one-letter words independently to the calibrated ordered pair. -/
def cross (s t : Gate) : ℝ := dot (run [s] directInput) (run [t] brokenInput)

private def zsign (b : Bool) : ℤ := if b then 1 else -1
private def zunit (a : Address) : ℍ[ℤ] := ⟨1,zsign a.1,zsign a.2.1,zsign a.2.2⟩
private def directZ : ℍ[ℤ] := ⟨2,-6,-5,-4⟩
private def brokenZ : ℍ[ℤ] := ⟨5,6,-2,-4⟩
private def actZ (s : Gate) (q : ℍ[ℤ]) : ℍ[ℤ] := zunit s.1*q*star (zunit s.2)
private def numerator (s t : Gate) : ℤ :=
  let q := actZ s directZ
  let r := actZ t brokenZ
  q.re*r.re + q.imI*r.imI + q.imJ*r.imJ + q.imK*r.imK

private def promote (q : ℍ[ℤ]) : ℍ[ℝ] := ⟨q.re,q.imI,q.imJ,q.imK⟩

private theorem promote_mul (q r : ℍ[ℤ]) : promote (q*r) = promote q * promote r := by
  ext <;> simp [promote] <;> ring

private theorem promote_star (q : ℍ[ℤ]) : promote (star q) = star (promote q) := by
  ext <;> simp [promote]

private theorem promote_unit (a : Address) : promote (zunit a) = (2:ℝ) • unit a := by
  have cast_sign (b : Bool) : (zsign b : ℝ) = sign b := by cases b <;> norm_num [sign,zsign]
  ext <;> simp [zunit,promote,unit,cast_sign] <;> ring

private theorem action (s : Gate) (q : ℍ[ℤ]) (v : ℍ[ℝ]) (hv : promote q = (9:ℝ) • v) :
    promote (actZ s q) = (36:ℝ) • run [s] v := by
  simp only [actZ,promote_mul,promote_star,promote_unit,hv,run,List.foldl_cons,List.foldl_nil,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  norm_num
  ext <;> simp <;> ring

private theorem cleared (s t : Gate) : (numerator s t : ℝ) = 1296 * cross s t := by
  have hd := action s directZ directInput (by ext <;> norm_num [promote,directZ,directInput])
  have hb := action t brokenZ brokenInput (by ext <;> norm_num [promote,brokenZ,brokenInput])
  have conv (q r : ℍ[ℤ]) : ((q.re*r.re + q.imI*r.imI + q.imJ*r.imJ + q.imK*r.imK : ℤ) : ℝ) =
      dot (promote q) (promote r) := by simp [dot,promote]
  unfold numerator cross
  rw [conv,hd,hb]
  simp [dot]; ring

private def achieves (s t : Gate) : Bool :=
  decide ((numerator s t = 0 ↔ s = t) ∧ (s ≠ t → 40 ≤ |numerator s t|))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem certificate : ∀ s t : Gate, achieves s t = true := by decide +kernel

private def witnessS : Gate := ((false,false,true),(false,false,false))
private def witnessT : Gate := ((true,false,true),(true,false,true))

/-- For the ordered orthonormal input pair of denominator nine, the actual
cross-route scalar product is zero precisely for equal addresses. Its sharp
absolute gap on distinct addresses is five over 162. -/
theorem calibrated_address_gap (s t : Gate) :
    (cross s t = 0 ↔ s = t) ∧ (s ≠ t → (5:ℝ)/162 ≤ |cross s t|) ∧
    (∃ u v : Gate, u ≠ v ∧ |cross u v| = (5:ℝ)/162) ∧
    dot directInput directInput = 1 ∧ dot brokenInput brokenInput = 1 ∧
    dot directInput brokenInput = 0 := by
  have facts : (numerator s t = 0 ↔ s = t) ∧ (s ≠ t → 40 ≤ |numerator s t|) :=
    of_decide_eq_true (certificate s t)
  have bridge := cleared s t
  have magnitude : ((|numerator s t| : ℤ) : ℝ) = 1296 * |cross s t| := by
    rw [Int.cast_abs, bridge, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1296)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← facts.1]
    constructor
    · intro hz; have h : (numerator s t : ℝ) = 0 := by rw [bridge,hz,mul_zero]
      exact_mod_cast h
    · intro hz; rw [hz,Int.cast_zero] at bridge; linarith
  · intro h
    have floor : (40:ℝ) ≤ (|numerator s t| : ℤ) := by exact_mod_cast facts.2 h
    linarith
  · refine ⟨witnessS,witnessT,by decide,?_⟩
    have w : numerator witnessS witnessT = -40 := by decide
    have hw := cleared witnessS witnessT
    rw [w] at hw
    rw [abs_of_neg (by norm_num at hw; linarith : cross witnessS witnessT < 0)]
    norm_num at hw
    linarith
  · norm_num [dot,directInput,brokenInput]

end D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation
