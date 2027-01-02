/- GID: D5/S3/QuadraticForms/BivariateTracialInvolutionCompression
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/BivariateTracialInvolutionCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact variance budget, weighted Hankel Cauchy bound and positive semidefinite residual compression for the bivariate quartic involution moment problem. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Matrix BigOperators
noncomputable section
set_option autoImplicit false
namespace D5.S3.QuadraticForms.BivariateTracialInvolutionCompression

lemma variance_budget {u v k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : -Real.sqrt (u*v) ≤ k) :
    Real.sqrt (2*(u^2+v^2)) ≤ 2*(u+v+k) := by
  have hs := Real.sq_sqrt (mul_nonneg hu hv)
  have hs0 := Real.sqrt_nonneg (u*v)
  have h0 : 0 ≤ u+v-Real.sqrt (u*v) := by nlinarith [sq_nonneg (u-v)]
  have h1 : 0 ≤ u+v+k := by linarith
  have h2 : 2*(u^2+v^2) ≤ (2*(u+v-Real.sqrt (u*v)))^2 := by
    nlinarith [sq_nonneg (u+v-2*Real.sqrt (u*v))]
  have h3 := Real.sq_sqrt (by positivity : 0 ≤ 2*(u^2+v^2))
  have h4 := Real.sqrt_nonneg (2*(u^2+v^2))
  have h5 : Real.sqrt (2*(u^2+v^2)) ≤ 2*(u+v-Real.sqrt (u*v)) := by nlinarith
  linarith

lemma compression_budget {g u v k : ℝ} (hg : 0 < g) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvar : 0 < u^2+v^2) (hk : -Real.sqrt (u*v) ≤ k) :
    let z := Real.sqrt ((u^2+v^2)/(2*g^2))
    0 < z ∧ 2*g^2*z+(u^2+v^2)/z ≤ 4*g*(u+v+k) := by
  dsimp
  let z := Real.sqrt ((u^2+v^2)/(2*g^2))
  have hz : 0 < z := Real.sqrt_pos.2 (div_pos hvar (by positivity))
  refine ⟨hz, ?_⟩
  change 2*g^2*z+(u^2+v^2)/z ≤ 4*g*(u+v+k)
  have hz2 : z^2 = (u^2+v^2)/(2*g^2) := Real.sq_sqrt (by positivity)
  have heq : 2*g^2*z*z = u^2+v^2 := by
    rw [mul_assoc, ← pow_two, hz2]
    field_simp
  have heq' : (u^2+v^2)/z = 2*g^2*z := by
    apply (div_eq_iff (ne_of_gt hz)).2
    linarith
  have hs : (2*g*z)^2 = 2*(u^2+v^2) := by nlinarith [heq]
  have hs' : Real.sqrt (2*(u^2+v^2)) = 2*g*z := by
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hb := variance_budget hu hv hk
  rw [hs'] at hb
  rw [heq']
  nlinarith [mul_le_mul_of_nonneg_left hb hg.le]

lemma residual_scalar {w0 w u x y : ℝ} (_h0 : 0 < w0) (_hw : 0 < w)
    (hlt : w < w0) :
    0 ≤ w0*(x+u*y)^2-w*x^2+(w0*w/(w0-w)*u^2)*y^2 := by
  have hd : 0 < w0-w := sub_pos.2 hlt
  have heq : w0*(x+u*y)^2-w*x^2+(w0*w/(w0-w)*u^2)*y^2 =
      ((w0-w)*x+w0*u*y)^2/(w0-w) := by
    field_simp
    ring
  rw [heq]
  positivity

section Residual
variable {n : Type*} [Fintype n]

def outer (v : n → ℝ) : Matrix n n ℝ := vecMulVec v v

def qform (H : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (H *ᵥ x)

lemma qform_outer (v x : n → ℝ) : qform (outer v) x = (x ⬝ᵥ v)^2 := by
  simp [qform, outer, Matrix.vecMulVec_mulVec, dotProduct_smul, pow_two, dotProduct_comm v x]

lemma qform_add (H K : Matrix n n ℝ) (x : n → ℝ) :
    qform (H+K) x = qform H x + qform K x := by
  simp [qform, Matrix.add_mulVec, dotProduct_add]
lemma qform_sub (H K : Matrix n n ℝ) (x : n → ℝ) :
    qform (H-K) x = qform H x - qform K x := by
  simp [qform, Matrix.sub_mulVec, dotProduct_sub]
lemma qform_smul (r : ℝ) (H : Matrix n n ℝ) (x : n → ℝ) :
    qform (r • H) x = r*qform H x := by
  simp [qform, Matrix.smul_mulVec, dotProduct_smul]

omit [Fintype n] in
lemma outer_hermitian (v : n → ℝ) : (outer v).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [outer, Matrix.vecMulVec_apply, mul_comm]

lemma residual_psd (H : Matrix n n ℝ) (v e : n → ℝ) {u w0 w : ℝ}
    (h0 : 0 < w0) (hw : 0 < w) (hlt : w < w0)
    (hH : (H - w0 • outer (v+u • e)).PosSemidef) :
    (H - w • outer v + (w0*w/(w0-w)*u^2) • outer e).PosSemidef := by
  have hHsymm : H.IsHermitian := by
    have h := hH.isHermitian.add ((outer_hermitian (v+u • e)).smul (k := w0) (by simp [IsSelfAdjoint]))
    simpa using h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (hHsymm.sub ((outer_hermitian v).smul (k := w) (by simp [IsSelfAdjoint]))).add
      ((outer_hermitian e).smul (by simp [IsSelfAdjoint]))
  intro x
  have hh := hH.dotProduct_mulVec_nonneg x
  change 0 ≤ qform (H - w0 • outer (v+u • e)) x at hh
  change 0 ≤ qform (H - w • outer v + (w0*w/(w0-w)*u^2) • outer e) x
  rw [qform_sub, qform_smul, qform_outer, dotProduct_add, dotProduct_smul] at hh
  simp only [smul_eq_mul] at hh
  rw [qform_add, qform_sub, qform_smul, qform_outer, qform_smul, qform_outer]
  have hr := residual_scalar (x := x ⬝ᵥ v) (y := x ⬝ᵥ e) (u := u) h0 hw hlt
  linarith

variable {ι : Type*} [Fintype ι]

def weightedH (m : ι → ℝ) (v : ι → n → ℝ) : Matrix n n ℝ :=
  ∑ i, m i • outer (v i)

def weightedVector (e : ι → ℝ) (v : ι → n → ℝ) : n → ℝ :=
  ∑ i, e i • v i

omit [Fintype n] in
lemma weightedH_hermitian (m : ι → ℝ) (v : ι → n → ℝ) :
    (weightedH m v).IsHermitian := by
  unfold Matrix.IsHermitian weightedH
  ext i j
  simp [outer, Matrix.vecMulVec_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma qform_weightedH (m : ι → ℝ) (v : ι → n → ℝ) (x : n → ℝ) :
    qform (weightedH m v) x = ∑ i, m i * (x ⬝ᵥ v i)^2 := by
  simp [weightedH, qform, Matrix.sum_mulVec, dotProduct_sum, outer,
    Matrix.vecMulVec_mulVec, Matrix.smul_mulVec, dotProduct_smul, pow_two, dotProduct_comm _ x]

lemma dot_weightedVector (e : ι → ℝ) (v : ι → n → ℝ) (x : n → ℝ) :
    x ⬝ᵥ weightedVector e v = ∑ i, e i * (x ⬝ᵥ v i) := by
  simp [weightedVector, dotProduct_sum, dotProduct_smul]

lemma weighted_cauchy (m e : ι → ℝ) (v : ι → n → ℝ) {Q : ℝ}
    (hm : ∀ i, 0 < m i) (hQ : 0 < Q) (hbound : (∑ i, (e i)^2 / m i) ≤ Q) :
    (weightedH m v - (1/Q) • outer (weightedVector e v)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (weightedH_hermitian m v).sub ((outer_hermitian _).smul (by simp [IsSelfAdjoint]))
  intro x
  change 0 ≤ qform (weightedH m v - (1/Q) • outer (weightedVector e v)) x
  rw [qform_sub, qform_smul, qform_outer, qform_weightedH, dot_weightedVector]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := fun i : ι => (e i)^2/m i) (g := fun i : ι => m i*(x ⬝ᵥ v i)^2)
    (r := fun i : ι => e i*(x ⬝ᵥ v i))
    (fun i _ => div_nonneg (sq_nonneg _) (hm i).le)
    (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
    (fun i _ => by
      have hmi := ne_of_gt (hm i)
      field_simp
      ring_nf
      exact le_rfl)
  have hsum : 0 ≤ ∑ i, m i*(x ⬝ᵥ v i)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
  have hb := mul_le_mul_of_nonneg_right hbound hsum
  have h := le_trans hc hb
  rw [one_div_mul_eq_div]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hQ).2
  simpa [mul_comm] using h

lemma outer_psd (v : n → ℝ) : (outer v).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (outer_hermitian v)
  intro x
  change 0 ≤ qform (outer v) x
  rw [qform_outer]
  positivity

lemma add_outer_psd (H : Matrix n n ℝ) (v : n → ℝ) {s : ℝ}
    (hH : H.PosSemidef) (hs : 0 ≤ s) : (H + s • outer v).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact hH.isHermitian.add ((outer_hermitian v).smul (by simp [IsSelfAdjoint]))
  intro x
  change 0 ≤ qform (H + s • outer v) x
  rw [qform_add, qform_smul, qform_outer]
  have hh := hH.dotProduct_mulVec_nonneg x
  change 0 ≤ qform H x at hh
  positivity

lemma leading_pd (H : Matrix n n ℝ) (v : n → ℝ) {w0 w : ℝ}
    (hH : H.PosDef) (h0 : (H - w0 • outer v).PosSemidef) (hlt : w < w0) :
    (H - w • outer v).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact hH.isHermitian.sub ((outer_hermitian v).smul (by simp [IsSelfAdjoint]))
  intro x hx
  change 0 < qform (H - w • outer v) x
  rw [qform_sub, qform_smul, qform_outer]
  have hh := hH.dotProduct_mulVec_pos hx
  change 0 < qform H x at hh
  have hs := h0.dotProduct_mulVec_nonneg x
  change 0 ≤ qform (H - w0 • outer v) x at hs
  rw [qform_sub, qform_smul, qform_outer] at hs
  by_cases he : x ⬝ᵥ v = 0
  · simpa [he] using hh
  · have he' : 0 < (x ⬝ᵥ v)^2 := sq_pos_of_ne_zero he
    have hp := mul_pos (sub_pos.2 hlt) he'
    nlinarith

lemma weighted_covariance (e x y : ι → ℝ) (he : ∀ i, 0 ≤ e i) :
    -Real.sqrt ((∑ i, e i*(x i)^2)*(∑ i, e i*(y i)^2)) ≤ ∑ i, e i*x i*y i := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := fun i : ι => e i*(x i)^2) (g := fun i : ι => e i*(y i)^2)
    (r := fun i : ι => e i*x i*y i)
    (fun i _ => mul_nonneg (he i) (sq_nonneg _))
    (fun i _ => mul_nonneg (he i) (sq_nonneg _))
    (fun i _ => by ring_nf; exact le_rfl)
  have hx : 0 ≤ ∑ i, e i*(x i)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _)
  have hy : 0 ≤ ∑ i, e i*(y i)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _)
  have hs := Real.sq_sqrt (mul_nonneg hx hy)
  have hs0 := Real.sqrt_nonneg ((∑ i, e i*(x i)^2)*(∑ i, e i*(y i)^2))
  nlinarith

end Residual

lemma compression_weight {w0 z : ℝ} (h0 : 0 < w0) (hz : 0 < z) :
    let w := w0/(1+w0*z)
    0 < w ∧ w < w0 ∧ w0*w/(w0-w) = 1/z ∧ 1/w = 1/w0+z := by
  dsimp
  let w := w0/(1+w0*z)
  have hd : 0 < 1+w0*z := by positivity
  have hw : 0 < w := div_pos h0 hd
  have hlt : w < w0 := by
    dsimp [w]
    apply (div_lt_iff₀ hd).2
    have := mul_pos h0 (mul_pos h0 hz)
    nlinarith
  refine ⟨hw,hlt,?_,?_⟩
  · change w0*w/(w0-w) = 1/z
    have he : (w0-w)*(1+w0*z) = w0*w0*z := by
      dsimp [w]
      field_simp
      ring
    apply (div_eq_div_iff (ne_of_gt (sub_pos.2 hlt)) (ne_of_gt hz)).2
    apply (mul_left_cancel₀ (ne_of_gt hd) (b := w0*w*z) (c := 1*(w0-w)))
    dsimp [w]
    field_simp
    ring
  · change 1/w = 1/w0+z
    dsimp [w]
    field_simp

section Hankel
/-- Actual degree-four univariate 3×3 Hankel matrix. -/
def hankel (h : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => h ⟨i.val+j.val, by omega⟩
def momentVec (a : ℝ) : Fin 3 → ℝ := ![1,a,a^2]
def endVec : Fin 3 → ℝ := ![0,0,1]
/-- Pure-moment subtraction with a fourth-only correction. -/
def adjusted (h : Fin 5 → ℝ) (a w s : ℝ) : Fin 5 → ℝ :=
  fun k => h k-w*a^k.val+(if k.val=4 then s else 0)

lemma outer_smul (v : Fin 3 → ℝ) (g : ℝ) : outer (g • v) = g^2 • outer v := by
  ext i j
  simp [outer, Matrix.vecMulVec_apply, pow_two]
  ring

variable {ι : Type*} [Fintype ι]

lemma weightedH_hankel (m a : ι → ℝ) :
    weightedH m (fun i => momentVec (a i)) = hankel (fun k => ∑ i, m i*(a i)^k.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedH, hankel, momentVec, outer, Matrix.sum_apply,
      pow_succ, mul_assoc]

lemma weightedVector_moment (e t : ι → ℝ) {g a u : ℝ}
    (h0 : (∑ i, e i)=g) (h1 : (∑ i, e i*t i)=g*a)
    (h2 : (∑ i, e i*(t i)^2)=g*(a^2+u)) :
    weightedVector e (fun i => momentVec (t i)) = g • (momentVec a+u • endVec) := by
  ext j
  fin_cases j <;> simp [weightedVector, momentVec, endVec, Finset.sum_apply, h0, h1, h2]

lemma hankel_weighted_cauchy (m e t : ι → ℝ) {g a u Q : ℝ}
    (hm : ∀ i, 0 < m i) (hQ : 0 < Q) (hbound : (∑ i, e i^2/m i) ≤ Q)
    (h0 : (∑ i, e i)=g) (h1 : (∑ i, e i*t i)=g*a)
    (h2 : (∑ i, e i*(t i)^2)=g*(a^2+u)) :
    (hankel (fun k => ∑ i, m i*(t i)^k.val) - (g^2/Q) •
      outer (momentVec a+u • endVec)).PosSemidef := by
  have h := weighted_cauchy m e (fun i => momentVec (t i)) hm hQ hbound
  rw [weightedH_hankel, weightedVector_moment e t h0 h1 h2, outer_smul, smul_smul] at h
  have hc : (1/Q)*g^2 = g^2/Q := by ring
  rw [hc] at h
  exact h

lemma adjusted_hankel (h : Fin 5 → ℝ) (a w s : ℝ) :
    hankel (adjusted h a w s) = hankel h - w • outer (momentVec a) + s • outer endVec := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hankel, adjusted, outer, momentVec, endVec, Matrix.vecMulVec_apply, pow_succ] <;> ring_nf
  all_goals simp

lemma hankel_residual_psd (h : Fin 5 → ℝ) (a u w0 w : ℝ) (h0 : 0 < w0)
    (hw : 0 < w) (hlt : w < w0)
    (hh : (hankel h - w0 • outer (momentVec a+u • endVec)).PosSemidef) :
    (hankel (adjusted h a w (w0*w/(w0-w)*u^2))).PosSemidef := by
  rw [adjusted_hankel]
  exact residual_psd _ _ _ h0 hw hlt hh

lemma compression_pair (hp hm : Fin 5 → ℝ) {a c g u v k w0 : ℝ}
    (hg : 0 < g) (h0 : 0 < w0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvar : 0 < u^2+v^2) (hk : -Real.sqrt (u*v) ≤ k)
    (hHp : (hankel hp - w0 • outer (momentVec a+u • endVec)).PosSemidef)
    (hHm : (hankel hm - w0 • outer (momentVec c+v • endVec)).PosSemidef) :
    ∃ w z : ℝ, 0 < w ∧ w < w0 ∧ 0 < z ∧ 1/w = 1/w0+z ∧
      (hankel (adjusted hp a w (u^2/z))).PosSemidef ∧
      (hankel (adjusted hm c w (v^2/z))).PosSemidef ∧
      2*g^2*z + u^2/z + v^2/z ≤ 4*g*(u+v+k) := by
  let z := Real.sqrt ((u^2+v^2)/(2*g^2))
  obtain ⟨hz,hbudget⟩ := compression_budget hg hu hv hvar hk
  change 0 < z at hz
  change 2*g^2*z+(u^2+v^2)/z ≤ _ at hbudget
  obtain ⟨hw,hlt,heq,hinv⟩ := compression_weight h0 hz
  let w := w0/(1+w0*z)
  change 0 < w at hw
  change w < w0 at hlt
  change w0*w/(w0-w) = 1/z at heq
  change 1/w = 1/w0+z at hinv
  refine ⟨w,z,hw,hlt,hz,hinv,?_,?_,?_⟩
  · have hh := hankel_residual_psd hp a u w0 w h0 hw hlt hHp
    rw [heq] at hh
    have hcoef : 1/z*u^2 = u^2/z := by ring
    rw [hcoef] at hh
    exact hh
  · have hh := hankel_residual_psd hm c v w0 w h0 hw hlt hHm
    rw [heq] at hh
    have hcoef : 1/z*v^2 = v^2/z := by ring
    rw [hcoef] at hh
    exact hh
  · rw [add_div] at hbudget
    linarith
lemma adjusted_add_psd (h : Fin 5 → ℝ) (a w s L : ℝ)
    (hh : (hankel (adjusted h a w s)).PosSemidef) (hL : 0 ≤ L) :
    (hankel (adjusted h a w (s+L))).PosSemidef := by
  rw [adjusted_hankel] at hh ⊢
  rw [add_smul, ← add_assoc]
  exact add_outer_psd _ _ hh hL

/-- Full scalar fourth-moment budget can be placed on a positive-variance
    sign, leaving deterministic marginals unaltered. -/
lemma compression_pair_exact_budget (hp hm : Fin 5 → ℝ) {a c g u v k w0 : ℝ}
    (hg : 0 < g) (h0 : 0 < w0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvar : 0 < u^2+v^2) (hk : -Real.sqrt (u*v) ≤ k)
    (hHp : (hankel hp - w0 • outer (momentVec a+u • endVec)).PosSemidef)
    (hHm : (hankel hm - w0 • outer (momentVec c+v • endVec)).PosSemidef) :
    ∃ w z s t : ℝ, 0 < w ∧ w < w0 ∧ 0 < z ∧ 1/w = 1/w0+z ∧ 0 ≤ s ∧ 0 ≤ t ∧
      (hankel (adjusted hp a w s)).PosSemidef ∧
      (hankel (adjusted hm c w t)).PosSemidef ∧
      2*g^2*z + s + t = 4*g*(u+v+k) ∧ (u=0 → s=0) ∧ (v=0 → t=0) := by
  obtain ⟨w,z,hw,hlt,hz,hinv,hp',hm',hb⟩ :=
    compression_pair hp hm hg h0 hu hv hvar hk hHp hHm
  let L := 4*g*(u+v+k) - (2*g^2*z+u^2/z+v^2/z)
  have hL : 0 ≤ L := sub_nonneg.mpr hb
  by_cases hx : 0 < u
  · refine ⟨w,z,u^2/z+L,v^2/z,hw,hlt,hz,hinv,by positivity,by positivity,
      adjusted_add_psd hp a w _ L hp' hL,hm',?_,?_,?_⟩
    · dsimp [L]; ring
    · intro he; linarith
    · intro he; simp [he]
  · have hzero : u=0 := le_antisymm (le_of_not_gt hx) hu
    have hy : 0 < v := by
      rw [hzero] at hvar
      by_contra hnot
      have hvz : v=0 := le_antisymm (le_of_not_gt hnot) hv
      simp [hvz] at hvar
    refine ⟨w,z,u^2/z,v^2/z+L,hw,hlt,hz,hinv,by positivity,by positivity,
      hp',adjusted_add_psd hm c w _ L hm' hL,?_,?_,?_⟩
    · dsimp [L]; ring
    · intro he; simp [he]
    · intro he; linarith
/-- Leading 2×2 principal Hankel block, whose positive definiteness
    excludes the spurious singular Hamburger fourth-moment case. -/
def leading (h : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => h ⟨i.val+j.val, by omega⟩

def leadingVec (a : ℝ) : Fin 2 → ℝ := ![1,a]

lemma adjusted_leading (h : Fin 5 → ℝ) (a w s : ℝ) :
    leading (adjusted h a w s) = leading h - w • outer (leadingVec a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leading, adjusted, leadingVec, outer, Matrix.vecMulVec_apply, pow_succ]

lemma leading_submatrix (h : Fin 5 → ℝ) (a u w : ℝ) :
    (hankel h - w • outer (momentVec a+u • endVec)).submatrix
      (fun i : Fin 2 => Fin.castLE (by decide : 2 ≤ 3) i)
      (fun i : Fin 2 => Fin.castLE (by decide : 2 ≤ 3) i) =
    leading h - w • outer (leadingVec a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hankel, leading, leadingVec, outer, momentVec, endVec, Matrix.vecMulVec_apply,
      Matrix.submatrix_apply]

lemma adjusted_leading_pd (h : Fin 5 → ℝ) {a u w0 w s : ℝ} (hlt : w < w0)
    (hpd : (leading h).PosDef)
    (hbound : (hankel h - w0 • outer (momentVec a+u • endVec)).PosSemidef) :
    (leading (adjusted h a w s)).PosDef := by
  rw [adjusted_leading]
  apply leading_pd _ _ hpd _ hlt
  have hh := hbound.submatrix (fun i : Fin 2 => Fin.castLE (by decide : 2 ≤ 3) i)
  rw [leading_submatrix] at hh
  exact hh
end Hankel
end D5.S3.QuadraticForms.BivariateTracialInvolutionCompression
