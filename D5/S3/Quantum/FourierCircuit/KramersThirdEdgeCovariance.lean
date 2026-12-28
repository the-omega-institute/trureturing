/- GID: D5/S3/Quantum/FourierCircuit/KramersThirdEdgeCovariance
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersThirdEdgeCovariance
   mirror-E: none(waiver:literal-third-edge-rebase)
   anchors: []
   utility: none
   digest: Actual relative scaled row rebasing and gauge-free third-edge covariance product. -/
import D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
noncomputable section
open Complex
namespace D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance
open scoped ComplexConjugate
theorem third_edge_covariance_product (A B p q : ℂ) (hA : normSq A=6) (hB : normSq B=6)
    (hp : normSq p=1) (hq : normSq q=1) :
    ((B*q)*(A*conj p)*conj (B*conj q)*conj (A*p)).re =
      36*(2*((q*conj p).re)^2-1) := by
  have hAA : A*conj A=(6:ℂ) := by rw [Complex.mul_conj,hA]; norm_num
  have hBB : B*conj B=(6:ℂ) := by rw [Complex.mul_conj,hB]; norm_num
  have hprod : (B*q)*(A*conj p)*conj (B*conj q)*conj (A*p) =
      (36:ℂ)*(q*conj p)^2 := by
    simp only [map_mul,Complex.conj_conj]
    calc
      _=(A*conj A)*(B*conj B)*(q*conj p)^2 := by ring
      _=_ := by rw [hAA,hBB]; norm_num
  have hu : normSq (q*conj p)=1 := by rw [Complex.normSq_mul,Complex.normSq_conj,hp,hq]; norm_num
  rw [Complex.normSq_apply] at hu
  rw [hprod]
  let z := q*conj p
  change (36*z^2).re=36*(2*z.re^2-1)
  change z.re*z.re+z.im*z.im=1 at hu
  calc
    _=36*(z*z).re := by rw [pow_two,Complex.mul_re]; norm_num
    _=36*(2*z.re^2-1) := by rw [Complex.mul_re]; nlinarith

open scoped Quaternion
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
theorem flatPair_scale_real (x y : Fin 3→ℝ) (m k : ℝ) (h : flatPair x y m) :
    flatPair (fun i=>k*x i) (fun i=>k*y i) (k^2*m) := by
  have hm (x : Fin 3→ℝ) : mean (fun i=>k*x i)=k*mean x := by unfold mean; ring
  have hf (x : Fin 3→ℝ) : mode (fun i=>k*x i)=(k:ℂ)*mode x := by
    apply Complex.ext <;> simp [mode,Complex.mul_re,Complex.mul_im] <;> ring
  have h0 : (⟨k*mean x,k*mean y⟩ : ℂ)=(k:ℂ)*⟨mean x,mean y⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rcases h with ⟨h0',h1,h2⟩
  unfold flatPair
  rw [hm,hm,h0,hf,hf]
  rw [show (k:ℂ)*mode x+Complex.I*((k:ℂ)*mode y)=(k:ℂ)*(mode x+Complex.I*mode y) by ring]
  simp only [map_mul,Complex.conj_ofReal]
  rw [show (k:ℂ)*conj (mode x)+Complex.I*((k:ℂ)*conj (mode y))=(k:ℂ)*(conj (mode x)+Complex.I*conj (mode y)) by ring]
  simp [Complex.normSq_mul,Complex.normSq_ofReal,h0',h1,h2,pow_two]

theorem flatPair_conjugation (x y : Fin 3→ℝ) (m : ℝ) (h : flatPair x y m) :
    flatPair x (fun i=> -y i) m := by
  have hm : mean (fun i=> -y i) = -(mean y) := by unfold mean; ring
  have hf : mode (fun i=> -y i) = -(mode y) := by apply Complex.ext <;> simp [mode] <;> ring
  rcases h with ⟨h0,h1,h2⟩
  unfold flatPair
  rw [hm,hf]
  constructor
  · simpa [Complex.normSq_apply] using h0
  · constructor
    · rw [show mode x+Complex.I*(-mode y)=conj (conj (mode x)+Complex.I*conj (mode y)) by simp]
      rwa [Complex.normSq_conj]
    · rw [show conj (mode x)+Complex.I*conj (-mode y)=conj (mode x+Complex.I*mode y) by simp]
      rwa [Complex.normSq_conj]

def reverseScaledRows (U : ScaledRows) : ScaledRows where
  row := fun i=>star (U.row i)
  row_norm := fun i=>by rw [Quaternion.normSq_star,U.row_norm]
  alpha_flat := by simpa [Quaternion.re_star,Quaternion.imI_star] using flatPair_conjugation _ _ _ U.alpha_flat
  beta_flat := by simpa [Quaternion.imJ_star,Quaternion.imK_star] using flatPair_scale_real _ _ _ (-1) U.beta_flat

def relativeScaledRows (U V : ScaledRows) (h : RowCompatible U V) : ScaledRows where
  row := fun i => (1/Real.sqrt 6:ℝ) • (star (U.row i)*V.row i)
  row_norm := fun i => by
    rw [Quaternion.normSq_smul,map_mul,Quaternion.normSq_star,U.row_norm,V.row_norm]
    have hs : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_pow,hs]; norm_num
  alpha_flat := by
    have hh := flatPair_scale_real _ _ _ (1/Real.sqrt 6) h.1
    have hs : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_pow,hs] at hh
    norm_num at hh
    simpa [Quaternion.re_smul,Quaternion.imI_smul,smul_eq_mul] using hh
  beta_flat := by
    have hh := flatPair_scale_real _ _ _ (1/Real.sqrt 6) h.2
    have hs : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_pow,hs] at hh
    norm_num at hh
    simpa [Quaternion.imJ_smul,Quaternion.imK_smul,smul_eq_mul] using hh

theorem actual_relative_rebase (U V : ScaledRows) (h : RowCompatible U V) :
    RowCompatible (reverseScaledRows U) (relativeScaledRows U V h) := by
  have hrow (i : Fin 3) : star ((reverseScaledRows U).row i)*(relativeScaledRows U V h).row i=(Real.sqrt 6:ℝ) • V.row i := by
    change star (star (U.row i))*((1/Real.sqrt 6:ℝ) • (star (U.row i)*V.row i))=_
    rw [star_star,mul_smul_comm,←mul_assoc]
    have hh := Quaternion.star_mul_self (star (U.row i))
    rw [star_star,Quaternion.normSq_star,U.row_norm] at hh
    rw [hh,Quaternion.coe_mul_eq_smul,smul_smul]
    have hs : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    have hsn : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    rw [show (1/Real.sqrt 6:ℝ)*6=Real.sqrt 6 by field_simp; nlinarith]
  have hs : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · have hh := flatPair_scale_real _ _ _ (Real.sqrt 6) V.alpha_flat
    rw [hs,mul_one] at hh
    convert hh using 1 <;> funext i <;> rw [hrow] <;> simp [smul_eq_mul]
  · have hh := flatPair_scale_real _ _ _ (Real.sqrt 6) V.beta_flat
    rw [hs,mul_one] at hh
    convert hh using 1 <;> funext i <;> rw [hrow] <;> simp [smul_eq_mul]

/-- The centered cross-spectrum gives the same third-edge covariance
with one norm square rather than a quartic real part. -/
theorem third_edge_covariance_cross_spectrum (A B p q : ℂ) (hA : normSq A=6) (hB : normSq B=6) :
    normSq ((A*p)*conj (B*q)+(A*conj p)*conj (B*conj q)) =
      144*((q*conj p).re)^2 := by
  have h : (A*p)*conj (B*q)+(A*conj p)*conj (B*conj q) =
      (A*conj B)*((2*(q*conj p).re : ℝ):ℂ) := by
    simp only [map_mul,Complex.conj_conj]
    have hz : p*conj q+q*conj p=((2*(q*conj p).re : ℝ):ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
    rw [←hz]
    ring
  rw [h,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,hA,hB,Complex.normSq_ofReal]
  ring

/-- Swapping the actual physical base rows takes the literal star
of each relative quaternion, which preserves both relative flatPair gates. -/
theorem actual_compatible_swap (U V : ScaledRows) (h : RowCompatible U V) :
    RowCompatible V U := by
  have hh (i : Fin 3) : star (V.row i)*U.row i=star (star (U.row i)*V.row i) := by simp
  constructor
  · have ha := flatPair_conjugation _ _ _ h.1
    convert ha using 1 <;> funext i <;> rw [hh] <;> simp <;> ring
  · have hb := flatPair_scale_real _ _ _ (-1) h.2
    norm_num at hb
    convert hb using 1 <;> funext i <;> rw [hh] <;> simp <;> ring

/-- The other vertex of the actual three-row triangle supplies a second
literal compatible pair without any extra projected-normal hypothesis. -/
theorem actual_relative_rebase_other (U V : ScaledRows) (h : RowCompatible U V) :
    RowCompatible (reverseScaledRows V) (relativeScaledRows V U (actual_compatible_swap U V h)) :=
  actual_relative_rebase V U (actual_compatible_swap U V h)

end D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance
#print axioms D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance.actual_relative_rebase
#print axioms D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance.third_edge_covariance_product

#print axioms D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance.third_edge_covariance_cross_spectrum

#print axioms D5.S3.Quantum.FourierCircuit.KramersThirdEdgeCovariance.actual_relative_rebase_other
