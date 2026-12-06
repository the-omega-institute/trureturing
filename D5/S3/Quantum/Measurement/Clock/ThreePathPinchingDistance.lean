/- GID: D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: [D5/S3/Quantum/Measurement/Auric/DiamondBounds]
   utility: none
   digest: Closest rephased scalar pinching model in a three-path eigensystem. -/
import D5.S3.Quantum.Measurement.Auric.DiamondBounds
import Mathlib.Tactic

noncomputable section
open Matrix Complex
open scoped Matrix ComplexOrder
namespace D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Measurement.Auric.DiamondBounds

abbrev Vec := Fin 3 → ℂ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private def mass (x : Vec) : ℝ := ∑ i, Complex.normSq (x i)
private def proj (x : Vec) : Mat := vecMulVec x (star x)

/-- A density matrix expressed in its ordered orthonormal eigenbasis. -/
def target (p q r : ℝ) : Mat := diagonal (fun i => ((![p,q,r] i : ℝ) : ℂ))

/-- The scalar pinching family on a normalized column x in the same basis, b=η/3. -/
def model (b : ℝ) (x : Vec) : Mat := b • (1:Mat) + (1-3*b) • proj x

/-- Within the path basis given by U, freely change the phases of the first column
while retaining its site probabilities. Equal site probabilities give the flat-path model. -/
def Rephased (U : unitaryGroup (Fin 3) ℂ) (x : Vec) : Prop :=
  (∑ i, Complex.normSq (x i)) = 1 ∧ ∃ phase : Vec, (∀ i, ‖phase i‖ = 1) ∧
    ∀ i, (U.val *ᵥ x) i = phase i * U.val i 0

private def coord (i : Fin 3) : Vec := Pi.single i 1

private theorem mass_coord (i : Fin 3) : mass (coord i) = 1 := by
  fin_cases i <;> norm_num [mass,coord,Fin.sum_univ_three,Pi.single_apply]

private theorem aligned (U : unitaryGroup (Fin 3) ℂ) : Rephased U (coord 0) := by
  refine ⟨mass_coord _,fun _ => 1,by simp,?_⟩
  simp [coord]

private theorem dotself (x : Vec) : star x ⬝ᵥ x = (mass x : ℂ) := by
  simp [mass,dotProduct,Complex.normSq_eq_conj_mul_self]

private theorem trace_proj (x : Vec) : (proj x).trace = (mass x : ℂ) := by
  rw [proj,trace_vecMulVec,dotProduct_comm,dotself]

private theorem proj_herm (x : Vec) : (proj x).IsHermitian := by
  simp [proj,Matrix.IsHermitian,conjTranspose_vecMulVec]

private theorem proj_effect (x : Vec) (hx : mass x=1) :
    (proj x).PosSemidef ∧ (1-proj x).PosSemidef := by
  have hd : star x ⬝ᵥ x = 1 := by rw [dotself,hx]; norm_num
  have hP : proj x * proj x = proj x := by simp [proj,vecMulVec_mul_vecMulVec,hd]
  have hQ : (1-proj x)ᴴ * (1-proj x) = 1-proj x := by
    rw [conjTranspose_sub,conjTranspose_one,(proj_herm x).eq]
    noncomm_ring [hP]
  constructor
  · have h := posSemidef_conjTranspose_mul_self (proj x)
    rwa [(proj_herm x).eq,hP] at h
  · rw [←hQ]; exact posSemidef_conjTranspose_mul_self _

private theorem proj_diag (y : Vec) (p q r : ℝ) :
    ((proj y)*(target p q r)).trace.re =
      p*normSq (y 0)+q*normSq (y 1)+r*normSq (y 2) := by
  simp [proj,target,Matrix.trace,Fin.sum_univ_three,Matrix.mul_diagonal,Matrix.vecMulVec_apply,
    Complex.mul_re,Complex.normSq_apply,star]; ring

private theorem orth_proj (x y : Vec) (h : star y ⬝ᵥ x = 0) :
    proj y * proj x = 0 := by
  simp [proj,vecMulVec_mul_vecMulVec,h]

private theorem tr_target (p q r : ℝ) : (target p q r).trace = ((p+q+r:ℝ):ℂ) := by
  simp [target,Fin.sum_univ_three]

private theorem tr_model (b : ℝ) (x : Vec) (hx : mass x=1) : (model b x).trace=1 := by
  simp [model,Matrix.trace_smul, trace_proj,hx,Matrix.trace_one,Complex.real_smul]
  ring

private theorem target_herm (p q r : ℝ) : (target p q r).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  funext i; simp

private theorem model_herm (b : ℝ) (x : Vec) : (model b x).IsHermitian :=
  (Matrix.isHermitian_one.smul (IsSelfAdjoint.all b)).add ((proj_herm x).smul (IsSelfAdjoint.all (1-3*b)))

private theorem complement (x : Vec) :
    ∃ y : Vec, mass y=1 ∧ y 2=0 ∧ star y ⬝ᵥ x=0 := by
  by_cases h : x 0=0 ∧ x 1=0
  · exact ⟨coord 0,mass_coord _,by simp [coord],by simp [coord,dotProduct,Pi.single_apply,h.1]⟩
  let v : Vec := ![star (x 1),-star (x 0),0]
  have horth : star v ⬝ᵥ x=0 := by simp [v,dotProduct,Fin.sum_univ_three]; ring
  have hv : 0 < mass v := by
    simp [mass,v,Fin.sum_univ_three,Complex.normSq_conj]
    by_contra! H
    have h0 := normSq_nonneg (x 0)
    have h1 := normSq_nonneg (x 1)
    apply h
    exact ⟨normSq_eq_zero.mp (by linarith),normSq_eq_zero.mp (by linarith)⟩
  let d := Real.sqrt (mass v)
  have hd : 0<d := Real.sqrt_pos.mpr hv
  have hd2 : d^2=mass v := Real.sq_sqrt hv.le
  refine ⟨fun i => ((d:ℂ)⁻¹)*v i,?_,by simp [v],?_⟩
  · simp only [mass,map_mul,map_inv₀,Complex.normSq_ofReal,← Finset.mul_sum]
    change (d*d)⁻¹ * mass v = 1
    rw [←pow_two]
    rw [hd2,inv_mul_cancel₀ hv.ne']
  · change (∑ i, star (((d:ℂ)⁻¹)*v i) * x i) = 0
    simp only [star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    change (∑ i, (star (v i) * (d:ℂ)⁻¹) * x i) = 0
    simp_rw [show ∀ i, (star (v i) * (d:ℂ)⁻¹) * x i = (d:ℂ)⁻¹ * (star (v i)*x i) by intro i; ring]
    rw [←Finset.mul_sum]; change _ * (star v ⬝ᵥ x)=0; rw [horth,mul_zero]

private theorem eval_model_orth (x y : Vec) (b : ℝ) (hy : mass y=1)
    (ho : star y ⬝ᵥ x=0) : ((proj y)*(model b x)).trace.re=b := by
  simp [model,orth_proj _ _ ho,Matrix.mul_add,Matrix.trace_smul,trace_proj,hy]

private theorem eval_coord_two (x : Vec) (b : ℝ) :
    ((proj (coord 2))*(model b x)).trace.re=b+(1-3*b)*normSq (x 2) := by
  simp [model,Matrix.mul_add,Matrix.trace_smul,proj,coord,
    vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct,Fin.sum_univ_three,Pi.single_apply,
    Complex.mul_re,Complex.normSq_apply,Complex.real_smul,star]

private theorem lower (p q r b : ℝ) (x : Vec) (hp : q≤p) (htr : p+q+r=1)
    (hb : b≤1/3) (hx : mass x=1) :
    (q-r)/2+|b-(q+r)/2| ≤ traceNorm (target p q r-model b x)/2 := by
  let D := target p q r-model b x
  have hd : D.IsHermitian := (target_herm _ _ _).sub (model_herm _ _)
  have ht : D.trace=0 := by simp [D,Matrix.trace_sub,tr_target,tr_model _ _ hx,htr]
  obtain ⟨y,hy,hy2,ho⟩ := complement x
  obtain ⟨hE,hE'⟩ := proj_effect y hy
  have hhi := twice_effect_trace_le_traceNorm D (proj y) hd ht hE hE'
  dsimp [D] at hhi
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,proj_diag,eval_model_orth _ _ _ hy ho,hy2] at hhi
  have hmy : normSq (y 0)+normSq (y 1)=1 := by simpa [mass,Fin.sum_univ_three,hy2] using hy
  obtain ⟨hF,hF'⟩ := proj_effect (coord 2) (mass_coord _)
  have hlo := twice_effect_trace_le_traceNorm (-D) (proj (coord 2)) hd.neg
    (by simp [ht]) hF hF'
  rw [traceNorm_neg] at hlo
  dsimp [D] at hlo
  rw [neg_sub,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,eval_coord_two,proj_diag] at hlo
  simp [coord] at hlo
  simp only [map_zero,mul_zero,add_zero] at hhi
  have hsum : q * (normSq (y 0)+normSq (y 1))=q := by rw [hmy,mul_one]
  have hhigh : 2*(q-b) ≤ traceNorm (target p q r-model b x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (normSq_nonneg (y 0))]
  have hlow : 2*(b-r) ≤ traceNorm (target p q r-model b x) := by
    nlinarith [mul_nonneg (show 0≤1-3*b by linarith) (normSq_nonneg (x 2))]
  rcases le_total ((q+r)/2) b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith


private theorem axis_model (b : ℝ) : model b (coord 0)=target (1-2*b) b b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model,coord,proj,target,Matrix.vecMulVec_apply,Complex.real_smul]
  all_goals ring

private theorem subtract_targets (a b c d e f : ℝ) :
    target a b c-target d e f=target (a-d) (b-e) (c-f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [target]

private theorem pos_target (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (target a b c).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i; fin_cases i <;> simp [ha,hb,hc]

private theorem at_min (p q r : ℝ) (hpq : q≤p) (hqr : r≤q) (ht : p+q+r=1) :
    traceNorm (target p q r-model ((q+r)/2) (coord 0))/2=(q-r)/2 := by
  let t := (q-r)/2
  have ht0 : 0≤t := by dsimp [t]; linarith
  have hD : target p q r-model ((q+r)/2) (coord 0) = target 0 t (-t) := by
    rw [axis_model,subtract_targets]
    congr 1 <;> (try dsimp [t]) <;> linarith
  have htr : (target 0 t (-t)).trace=0 := by simp [tr_target]
  have hpos := pos_target 0 t 0 (by norm_num) ht0 (by norm_num)
  have hmajor : (target 0 t 0-target 0 t (-t)).PosSemidef := by
    simpa [subtract_targets] using (pos_target 0 0 t (by norm_num) (by norm_num) ht0)
  have hu := traceNorm_le_twice_trace_of_majorant _ _ htr hpos hmajor
  have hl := lower p q r ((q+r)/2) (coord 0) hpq ht (by linarith) (mass_coord _)
  simp only [sub_self,abs_zero,add_zero] at hl
  rw [hD] at hl ⊢
  simp [tr_target] at hu
  dsimp [t] at hu; linarith

/-- The allowed squared site amplitudes belong to the first eigenvector column of U.
The distance uses actual trace norms of differences of the complete matrices. -/
theorem sharp (U : unitaryGroup (Fin 3) ℂ) (p q r : ℝ) (hr : 0≤r) (hqr : r≤q)
    (hpq : q≤p) (ht : p+q+r=1) :
    IsLeast {d : ℝ | ∃ b : ℝ, ∃ x : Vec, 0≤b ∧ b≤1/3 ∧ Rephased U x ∧
      traceNorm (target p q r-model b x)/2=d} ((q-r)/2) ∧
    ((∃ b : ℝ, ∃ x : Vec, 0≤b ∧ b≤1/3 ∧ Rephased U x ∧ target p q r=model b x) ↔ q=r) ∧
    (∀ b : ℝ, ∀ x : Vec, 0≤b → b≤1/3 → Rephased U x →
      (q-r)/2+|b-(q+r)/2| ≤ traceNorm (target p q r-model b x)/2) := by
  have h0 : 0≤(q+r)/2 := by linarith
  have h1 : (q+r)/2≤1/3 := by linarith
  refine ⟨⟨⟨(q+r)/2,coord 0,h0,h1,aligned _,at_min _ _ _ hpq hqr ht⟩,?_⟩,⟨?_,?_⟩,fun b x _ hb hx => lower _ _ _ _ _ hpq ht hb hx.1⟩
  · rintro d ⟨b,x,_,hb,hx,rfl⟩
    have h := lower _ _ _ _ _ hpq ht hb hx.1
    linarith [abs_nonneg (b-(q+r)/2)]
  · rintro ⟨b,x,_,hb,hx,he⟩
    have hl := lower _ _ _ _ _ hpq ht hb hx.1
    rw [he,sub_self] at hl
    have hz : traceNorm (0:Mat)=0 := by
      have h := traceNorm_of_posSemidef (show (0:Mat).PosSemidef from .zero)
      simpa using congrArg Complex.re h
    rw [hz] at hl; linarith [abs_nonneg (b-(q+r)/2)]
  · intro he
    refine ⟨(q+r)/2,coord 0,h0,h1,aligned _,?_⟩
    rw [axis_model]; congr 1 <;> linarith

end D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance
