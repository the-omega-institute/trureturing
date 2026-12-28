/- GID: D5/S3/Quantum/FourierCircuit/KramersTwoPhysicalPhaseRigidity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersTwoPhysicalPhaseRigidity
   mirror-E: none(waiver:physical-two-phase-rigidity-sign-core)
   anchors: []
   utility: none
   digest: Exact scalar sign obstruction and sharp short-axis algebraic restriction in the two physical cubic phase classification. -/
import D5.S3.Quantum.FourierCircuit.KramersCriticalPhaseUniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Log
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersTwoPhysicalPhaseRigidity

/-- The swapped-offset nonzero-flipped-mean branch of the actual
half-angle reduction has no solution. Here W=sin²(Σ), Z=cos²(Δ),
C=CE, S=ST, P is the real offset rotation, and g=P cosΔ dot. -/
theorem nonzero_flipped_mean_sign_obstruction
    (W Z C S P g : ℝ)
    (hW : 0<W) (hW2 : W<1/2)
    (hZ : 0<Z) (hZ1 : Z≤1)
    (hC : C=Z-W) (hS : S=Z+W-1)
    (hP : P^2=3*W-1/2)
    (hEq : P^2*C^2=(1-W)*(1+S)^2)
    (hdot : 2*C*g= -(1+S)*(1+C-C^2-S^2))
    (hgate : -8*g=6-4*P^2-4*Z) : False := by
  have hP1 : P^2≤1 := by linarith only [hW2,hP]
  have hCneg : C<0 := by
    by_contra! hc
    have hc1 : C≤1-W := by linarith only [hC,hZ1]
    have hone : 0<1-W := by linarith only [hW2]
    have h0 : 0≤C*(4*(1-W)-C) := mul_nonneg hc (by linarith)
    have h1 : 0<4*(1-W)*W := by positivity
    have h2 : 0<W*(C*(4*(1-W)-C)+4*(1-W)*W) :=
      mul_pos hW (by linarith only [h0,h1])
    have h3 : 0≤(1-P^2)*C^2 := mul_nonneg (by linarith only [hP1]) (sq_nonneg _)
    have h4 : (1-W)*(C+2*W)^2=P^2*C^2 := by
      rw [show C+2*W=1+S by linarith only [hC,hS], ← hEq]
    nlinarith only [h2,h3,h4]
  have hClo : -W<C := by linarith only [hC,hZ]
  have hSneg : S<0 := by linarith only [hS,hC,hCneg,hW2]
  have hSlo : W-1<S := by linarith only [hS,hZ]
  have hcSq : C^2<W^2 := by
    nlinarith only [mul_pos (show 0<W+C by linarith only [hClo])
      (show 0<W-C by linarith only [hW,hCneg])]
  have hsSq : S^2<(1-W)^2 := by
    nlinarith only [mul_pos (show 0<1-W+S by linarith only [hSlo])
      (show 0<1-W-S by linarith only [hW2,hSneg])]
  have hN : 0<1+C-C^2-S^2 := by
    nlinarith only [hcSq,hsSq,hClo,mul_pos hW (show 0<1-2*W by linarith only [hW2])]
  have h1S : 0<1+S := by linarith only [hS,hW,hZ]
  have hg : 0<g := by
    by_contra! hh
    have hnon : 0≤2*C*g := by
      have h := mul_nonneg_of_nonpos_of_nonpos hCneg.le hh
      linarith
    nlinarith only [hdot,hnon,mul_pos h1S hN]
  have hZ2 : Z<1/2 := by linarith only [hC,hCneg,hW2]
  linarith only [hg,hZ2,hP1,hgate]

/-- The zero-flipped-mean branch with unmatched covariance modes
forces the small algebraic axis: Z=cos²(Δ)≤3/2−√2. -/
theorem zero_flipped_mean_cap (Z P : ℝ)
    (hz : 0<Z) (hz1 : Z<1) (hp : P^2≤1)
    (he : P^2*(Z-1/2)^2=Z*(3/2-Z)^2) :
    Z≤3/2-Real.sqrt 2 := by
  have hnon : 0≤(1-P^2)*(Z-1/2)^2 :=
    mul_nonneg (by linarith only [hp]) (sq_nonneg _)
  have hfact : (Z-1)*(4*Z^2-12*Z+1)≤0 := by
    nlinarith only [he,hnon]
  have hquad : 0≤4*Z^2-12*Z+1 := by
    by_contra! hh
    have h := mul_pos_of_neg_of_neg (show Z-1<0 by linarith only [hz1]) hh
    linarith only [h,hfact]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hsq : (3/2-Z)^2≥(Real.sqrt 2)^2 := by nlinarith only [hquad,hs]
  by_contra! hh
  have h : 0<(Real.sqrt 2-(3/2-Z))*(Real.sqrt 2+(3/2-Z)) :=
    mul_pos (by linarith only [hh]) (by linarith [Real.sqrt_nonneg 2,hz1])
  nlinarith only [hsq,h]

/-- Both covariance signs in the short-axis branch are necessarily
opposite (and the actual axis square is at most 24−16√2). -/
theorem zero_flipped_mean_handedness (Z P C S : ℝ)
    (hz : 0<Z) (hz1 : Z<1) (hp : P^2≤1)
    (he : P^2*(Z-1/2)^2=Z*(3/2-Z)^2)
    (hc : C=Z-1/2) (hs : S=Z-1/2) :
    16*Z≤24-16*Real.sqrt 2 ∧ C<0 ∧ S<0 := by
  have h := zero_flipped_mean_cap Z P hz hz1 hp he
  have hroot : 1<Real.sqrt 2 := by
    by_contra! hh
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+Real.sqrt 2 by positivity)]
  exact ⟨by linarith only [h],by linarith only [hc,h,hroot],by linarith only [hs,h,hroot]⟩


open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

/-- A real nonzero horizontal ellipse endpoint fixes the square of
its phase, without any trigonometric branch choices. -/
theorem horizontal_endpoint_square (d f h : ℂ)
    (hd : Complex.normSq d=1) (hf : Complex.normSq f=1)
    (hh : Complex.normSq h=1)
    (hX : ellipseX d f≠0)
    (hz : (ellipseX d f*h).im=0) : h^2=d*conj f := by
  have hd' : d*conj d=1 := by rw [Complex.mul_conj,hd]; norm_num
  have hf' : f*conj f=1 := by rw [Complex.mul_conj,hf]; norm_num
  have hh' : h*conj h=1 := by rw [Complex.mul_conj,hh]; norm_num
  have hreal : ellipseX d f*h=conj (ellipseX d f*h) := by
    apply Complex.ext
    · simp
    · rw [Complex.conj_im,hz,neg_zero]
  rw [map_mul] at hreal
  have hprod : ellipseX d f*(d*conj f)=conj (ellipseX d f) := by
    simp [ellipseX]
    linear_combination (d*conj d)*hf'+hd'
  have hhprod : ellipseX d f*h^2=conj (ellipseX d f) := by
    linear_combination h*hreal+conj (ellipseX d f)*hh'
  exact (mul_left_cancel₀ hX) (hhprod.trans hprod.symm)

private theorem half_harmonic (p z : ℂ) (a b C : ℝ)
    (hp : Complex.normSq p=1) (hz : Complex.normSq z=1)
    (he : ((a:ℂ)+(b:ℂ)*z^2)*p^3= -(C:ℂ)*conj (z^2)) :
    (a:ℂ)*conj z+(b:ℂ)*z= -(C:ℂ)*(conj (p*z))^3 := by
  have hzc : z*conj z=1 := by rw [Complex.mul_conj,hz]; norm_num
  have hj : Complex.normSq (p*z)=1 := by rw [Complex.normSq_mul,hp,hz]; norm_num
  have hj3 : (p*z)^3*(conj (p*z))^3=1 := by rw [←mul_pow,Complex.mul_conj,hj]; norm_num
  have ho : ((a:ℂ)*conj z+(b:ℂ)*z)*(p*z)^3= -(C:ℂ) := by
    calc
      _ = (((a:ℂ)+(b:ℂ)*z^2)*p^3)*z^2 := by
        linear_combination (a:ℂ)*p^3*z^2*hzc
      _ = -(C:ℂ)*conj (z^2)*z^2 := by rw [he]
      _ = _ := by
        rw [map_pow]
        linear_combination -(C:ℂ)*(z*conj z+1)*hzc
  calc
    _ = ((a:ℂ)*conj z+(b:ℂ)*z)*((p*z)^3*(conj (p*z))^3) := by rw [hj3,mul_one]
    _ = (((a:ℂ)*conj z+(b:ℂ)*z)*(p*z)^3)*(conj (p*z))^3 := by ring
    _ = _ := by rw [ho]

/-- The common unit half-covariance harmonic is attached to the
literal physical cubic rather than an independently supplied phase. -/
theorem actual_joint_half_mode_harmonic (U V : Incident) (h z w : ℂ)
    (hU : covariance U≠0) (hV : covariance V≠0)
    (hh : Complex.normSq h=1) (hc : h^3=relativeKappa U V)
    (hz : Complex.normSq z=1) (hw : Complex.normSq w=1)
    (hzd : z^2=covMode U) (hwf : w^2=covMode V)
    (hzw : z=h*w) :
    let J := mode U.x*z
    (mean U.x:ℂ)*conj z+(mean U.y:ℂ)*z= -(covariance U:ℂ)*(conj J)^3 ∧
      (mean V.x:ℂ)*conj w+(mean V.y:ℂ)*w= -(covariance V:ℂ)*(conj J)^3 := by
  let p := mode U.x
  let r := mode V.x
  have hp : Complex.normSq p=1 := (actual_mode_gates U).1
  have hr : Complex.normSq r=1 := (actual_mode_gates V).1
  have hpc : p*conj p=1 := by rw [Complex.mul_conj,hp]; norm_num
  have hcube := actual_relative_kappa U V hU hV
  change (conj p*r)^3=relativeKappa U V at hcube
  have hpr : (p*h)^3=r^3 := by
    rw [mul_pow,hc,←hcube,←mul_pow,←mul_assoc,hpc,one_mul]
  have hVU : Complex.normSq (p*h)=1 := by rw [Complex.normSq_mul,hp,hh]; norm_num
  have hu0 := actual_incident_phase_cube U
  have hv0 := actual_incident_phase_cube V
  rw [←hzd] at hu0
  rw [←hwf] at hv0
  have hv1 : ((mean V.x:ℂ)+(mean V.y:ℂ)*w^2)*(p*h)^3 =
      -(covariance V:ℂ)*conj (w^2) := by rw [hpr]; exact hv0
  have hu := half_harmonic p z (mean U.x) (mean U.y) (covariance U) hp hz hu0
  have hv := half_harmonic (p*h) w (mean V.x) (mean V.y) (covariance V) hVU hw hv1
  rw [mul_assoc,←hzw] at hv
  exact ⟨hu,hv⟩

/-- A strictly positive horizontal ellipse endpoint on the actual
physical cubic admits aligned half-covariance modes with a common
harmonic; this is the literal supplier for the written elimination. -/
theorem actual_horizontal_half_mode_exists (U V : Incident) (h : ℂ)
    (hU : covariance U≠0) (hV : covariance V≠0)
    (hh : Complex.normSq h=1) (hc : h^3=relativeKappa U V)
    (hX : ellipseX (covMode U) (covMode V)≠0)
    (hreal : (ellipseX (covMode U) (covMode V)*h).im=0) :
    ∃ z w : ℂ, Complex.normSq z=1 ∧ Complex.normSq w=1 ∧
      z^2=covMode U ∧ w^2=covMode V ∧ z=h*w ∧
      ((mean U.x:ℂ)*conj z+(mean U.y:ℂ)*z= -(covariance U:ℂ)*(conj (mode U.x*z))^3) ∧
      ((mean V.x:ℂ)*conj w+(mean V.y:ℂ)*w= -(covariance V:ℂ)*(conj (mode U.x*z))^3) := by
  let d := covMode U
  let f := covMode V
  have hd : Complex.normSq d=1 := covMode_unit U
  have hf : Complex.normSq f=1 := covMode_unit V
  have hds : d≠0 := by intro he; rw [he,Complex.normSq_zero] at hd; norm_num at hd
  have he := horizontal_endpoint_square d f h hd hf hh hX hreal
  let z := Complex.exp (Complex.log d/2)
  have hz2 : z^2=d := by
    dsimp [z]
    rw [←Complex.exp_nat_mul]
    have hh' : ((2:ℕ):ℂ)*(Complex.log d/2)=Complex.log d := by push_cast; ring
    rw [hh',Complex.exp_log hds]
  have hzn := congrArg Complex.normSq hz2
  rw [map_pow,hd] at hzn
  have hz : Complex.normSq z=1 := by
    nlinarith [Complex.normSq_nonneg z]
  let w := z*conj h
  have hw : Complex.normSq w=1 := by dsimp [w]; rw [Complex.normSq_mul,Complex.normSq_conj,hz,hh]; norm_num
  have hdc : d*conj d=1 := by rw [Complex.mul_conj,hd]; norm_num
  have hhc : h*conj h=1 := by rw [Complex.mul_conj,hh]; norm_num
  have hw2 : w^2=f := by
    dsimp [w]
    rw [mul_pow,hz2,←map_pow,he,map_mul]
    simp
    linear_combination f*hdc
  have hzw : z=h*w := by
    dsimp [w]
    calc
      _ = z*(h*conj h) := by rw [hhc,mul_one]
      _ = _ := by ring
  have ha := actual_joint_half_mode_harmonic U V h z w hU hV hh hc hz hw hz2 hw2 hzw
  exact ⟨z,w,hz,hw,hz2,hw2,hzw,ha⟩


/-- Along the remaining zero-flipped-mean branch the repeated axis
also has a nonzero sharp mean-sphere lower window. -/
theorem zero_flipped_mean_lower_cap (Z A B c : ℝ)
    (hz : 0≤Z) (hz1 : Z≤1) (hc : c^2=Z)
    (hn : A^2+B^2=4) (hg : (A-2*c)^2+B^2=6) :
    5/2-Real.sqrt 6≤Z := by
  have ha : A^2≤4 := by nlinarith only [hn,sq_nonneg B]
  have hcross : -4*A*c=2-4*Z := by nlinarith only [hg,hn,hc]
  have hsquare := congrArg (fun x : ℝ => x^2) hcross
  have hprod := congrArg (fun x : ℝ => 16*A^2*x) hc
  have hbound : 16*A^2*Z≤64*Z := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hz]
  have hpoly : Z^2-5*Z+1/4≤0 := by nlinarith only [hsquare,hprod,hbound]
  have hR : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  by_contra! hh
  have h := mul_pos (show 0<5/2-Z-Real.sqrt 6 by linarith only [hh])
    (show 0<5/2-Z+Real.sqrt 6 by linarith [hz1,Real.sqrt_nonneg 6])
  nlinarith only [h,hR,hpoly]

end D5.S3.Quantum.FourierCircuit.KramersTwoPhysicalPhaseRigidity
