/- GID: D5/S3/Quantum/FourierCircuit/KramersPhysicalMinorityGap
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhysicalMinorityGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact physical middle-minority axial sign obstruction and component-profile gap bound from actual Hopf Gram columns. -/
import D5.S3.Quantum.FourierCircuit.KramersPhysicalGramDefect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
open Matrix
open scoped Matrix BigOperators

namespace D5.S3.Quantum.FourierCircuit.KramersPhysicalMinorityGap
open KramersPhysicalGramDefect

/-- Literal product of the two axial projections of an actual unit physical axis. -/
def axialProduct (X : M3) (n : V3) (u v : Fin 3) : ℝ :=
  axialProjection X n u * axialProjection X n v

private theorem transverse_cauchy (X : M3) (n : V3) (u v : Fin 3) (x y : ℝ)
    (hn : n ⬝ᵥ n=1)
    (hU : (fun i => X i u) ⬝ᵥ (fun i => X i u)=1)
    (hV : (fun i => X i v) ⬝ᵥ (fun i => X i v)=1)
    (hx : (axialProjection X n u)^2=x)
    (hy : (axialProjection X n v)^2=y) :
    |(X.transpose*X) u v-axialProduct X n u v| ≤ Real.sqrt ((1-x)*(1-y)) := by
  let U : V3 := fun i => X i u
  let V : V3 := fun i => X i v
  let a := axialProjection X n u
  let b := axialProjection X n v
  let Ur := U-a • n
  let Vr := V-b • n
  have ha : U ⬝ᵥ n=a := rfl
  have hb : V ⬝ᵥ n=b := rfl
  have hnU : n ⬝ᵥ U=a := by rw [dotProduct_comm,ha]
  have hnV : n ⬝ᵥ V=b := by rw [dotProduct_comm,hb]
  change U ⬝ᵥ U=1 at hU
  change V ⬝ᵥ V=1 at hV
  change a^2=x at hx
  change b^2=y at hy
  have hUU : Ur ⬝ᵥ Ur=1-x := by
    simp only [Ur,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hU,ha,hnU,hn]
    linear_combination -hx
  have hVV : Vr ⬝ᵥ Vr=1-y := by
    simp only [Vr,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hV,hb,hnV,hn]
    linear_combination -hy
  have hUV : Ur ⬝ᵥ Vr=(X.transpose*X) u v-axialProduct X n u v := by
    change Ur ⬝ᵥ Vr=U ⬝ᵥ V-a*b
    simp only [Ur,Vr,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,ha,hnV,hn]
    ring
  have hcs : (Ur ⬝ᵥ Vr)^2 ≤ (Ur ⬝ᵥ Ur)*(Vr ⬝ᵥ Vr) := by
    simpa only [dotProduct,pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin 3)) Ur Vr)
  rw [hUU,hVV,hUV] at hcs
  exact Real.abs_le_sqrt hcs

/-- When the relative axial sign of the actual two Hopf columns is a
minority at the middle row of a strictly increasing Gram profile, the
two constant axial squares sum strictly below one. The smaller adjacent
component-profile gap is quantitatively bounded by that deficit. -/
theorem middle_minority_axial_gap (L M H : M3) (nl nm nh : V3) (u v : Fin 3)
    (x y : ℝ) (hx0 : 0<x) (hx1 : x<1) (hy0 : 0<y) (hy1 : y<1)
    (hnl : nl ⬝ᵥ nl=1) (hnm : nm ⬝ᵥ nm=1) (hnh : nh ⬝ᵥ nh=1)
    (hL : ∀ j, (fun i => L i j) ⬝ᵥ (fun i => L i j)=1)
    (hM : ∀ j, (fun i => M i j) ⬝ᵥ (fun i => M i j)=1)
    (hH : ∀ j, (fun i => H i j) ⬝ᵥ (fun i => H i j)=1)
    (hxl : (axialProjection L nl u)^2=x) (hyl : (axialProjection L nl v)^2=y)
    (hxm : (axialProjection M nm u)^2=x) (hym : (axialProjection M nm v)^2=y)
    (hxh : (axialProjection H nh u)^2=x) (hyh : (axialProjection H nh v)^2=y)
    (hordL : (L.transpose*L) u v < (M.transpose*M) u v)
    (hordH : (M.transpose*M) u v < (H.transpose*H) u v)
    (hsign :
        (axialProduct L nl u v=Real.sqrt (x*y) ∧
         axialProduct M nm u v= -Real.sqrt (x*y) ∧
         axialProduct H nh u v=Real.sqrt (x*y)) ∨
        (axialProduct L nl u v= -Real.sqrt (x*y) ∧
         axialProduct M nm u v=Real.sqrt (x*y) ∧
         axialProduct H nh u v= -Real.sqrt (x*y))) :
    x+y<1 ∧
      min (((M.transpose*M) u v-(L.transpose*L) u v)/2)
          (((H.transpose*H) u v-(M.transpose*M) u v)/2) *
        (Real.sqrt ((1-x)*(1-y))+Real.sqrt (x*y)) ≤ 1-x-y := by
  let A := Real.sqrt (x*y)
  let R := Real.sqrt ((1-x)*(1-y))
  let gl := (L.transpose*L) u v
  let gm := (M.transpose*M) u v
  let gh := (H.transpose*H) u v
  have hL' := abs_le.mp (transverse_cauchy L nl u v x y hnl (hL u) (hL v) hxl hyl)
  have hM' := abs_le.mp (transverse_cauchy M nm u v x y hnm (hM u) (hM v) hxm hym)
  have hH' := abs_le.mp (transverse_cauchy H nh u v x y hnh (hH u) (hH v) hxh hyh)
  change -R≤gl-axialProduct L nl u v ∧ gl-axialProduct L nl u v≤R at hL'
  change -R≤gm-axialProduct M nm u v ∧ gm-axialProduct M nm u v≤R at hM'
  change -R≤gh-axialProduct H nh u v ∧ gh-axialProduct H nh u v≤R at hH'
  change gl<gm at hordL
  change gm<gh at hordH
  change (axialProduct L nl u v=A ∧ axialProduct M nm u v= -A ∧ axialProduct H nh u v=A) ∨
    (axialProduct L nl u v= -A ∧ axialProduct M nm u v=A ∧ axialProduct H nh u v= -A) at hsign
  have hgap : min ((gm-gl)/2) ((gh-gm)/2) ≤ R-A := by
    rcases hsign with ⟨sL,sM,_⟩ | ⟨_,sM,sH⟩
    · rw [sL] at hL'
      rw [sM] at hM'
      exact le_trans (min_le_left _ _) (by linarith only [hL'.1,hM'.2])
    · rw [sM] at hM'
      rw [sH] at hH'
      exact le_trans (min_le_right _ _) (by linarith only [hM'.1,hH'.2])
  have hdpos : 0<min ((gm-gl)/2) ((gh-gm)/2) := lt_min (by linarith) (by linarith)
  have hRA : A<R := by linarith only [hdpos,hgap]
  have hAp : 0<A := Real.sqrt_pos.mpr (mul_pos hx0 hy0)
  have hRp : 0<R := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1))
  have hA2 : A^2=x*y := Real.sq_sqrt (mul_nonneg hx0.le hy0.le)
  have hR2 : R^2=(1-x)*(1-y) := Real.sq_sqrt
    (mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hy1.le))
  have hfactor : (R-A)*(R+A)=1-x-y := by linear_combination hR2-hA2
  have hp : 0<(R-A)*(R+A) := mul_pos (sub_pos.mpr hRA) (add_pos hRp hAp)
  constructor
  · linarith only [hp,hfactor]
  · change min ((gm-gl)/2) ((gh-gm)/2)*(R+A) ≤ 1-x-y
    rw [←hfactor]
    exact mul_le_mul_of_nonneg_right hgap (add_nonneg hRp.le hAp.le)

/-- Relative sign between two targets in a row; row orientation sign cancels. -/
def relativeSign (e : Fin 3 → Fin 3 → Bool) (r u v : Fin 3) : Bool :=
  e r u == e r v

private theorem middle_minor_sign :
    ∀ e : Fin 3 → Fin 3 → Bool,
      (∀ u v, u≠v → ∃ r s, relativeSign e r u v ≠ relativeSign e s u v) →
      ∃ u v, u≠v ∧ relativeSign e 0 u v=relativeSign e 2 u v ∧
        relativeSign e 1 u v≠relativeSign e 0 u v := by decide

def realSign (b : Bool) : ℝ := if b then 1 else -1

private theorem realSign_sq (b : Bool) : (realSign b)^2=1 := by
  cases b <;> norm_num [realSign]

private theorem realSign_product (a b : Bool) :
    realSign a*realSign b=if a==b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [realSign]

/-- For distinct projective physical axial sign columns on a fixed anchor,
some actual target pair has the minority at the common middle row.
The literal constant magnitudes and ordered Gram profiles therefore force
the stated strict squared-axial deficit and quantitative gap for that pair.
The H2 matching argument that supplies the sign-column hypothesis is written
separately; the native implication uses actual oriented projections. -/
theorem distinct_sign_columns_physical_gap
    (L M H : M3) (nl nm nh : V3) (x : Fin 3 → ℝ) (e : Fin 3 → Fin 3 → Bool)
    (hx0 : ∀ i, 0<x i) (hx1 : ∀ i, x i<1)
    (hnl : nl ⬝ᵥ nl=1) (hnm : nm ⬝ᵥ nm=1) (hnh : nh ⬝ᵥ nh=1)
    (hL : ∀ j, (fun i => L i j) ⬝ᵥ (fun i => L i j)=1)
    (hM : ∀ j, (fun i => M i j) ⬝ᵥ (fun i => M i j)=1)
    (hH : ∀ j, (fun i => H i j) ⬝ᵥ (fun i => H i j)=1)
    (hmagL : ∀ i, axialProjection L nl i=realSign (e 0 i)*Real.sqrt (x i))
    (hmagM : ∀ i, axialProjection M nm i=realSign (e 1 i)*Real.sqrt (x i))
    (hmagH : ∀ i, axialProjection H nh i=realSign (e 2 i)*Real.sqrt (x i))
    (hcols : ∀ u v, u≠v → ∃ r s, relativeSign e r u v ≠ relativeSign e s u v)
    (hordL : ∀ u v, u≠v → (L.transpose*L) u v < (M.transpose*M) u v)
    (hordH : ∀ u v, u≠v → (M.transpose*M) u v < (H.transpose*H) u v) :
    ∃ u v, u≠v ∧ x u+x v<1 ∧
      min (((M.transpose*M) u v-(L.transpose*L) u v)/2)
          (((H.transpose*H) u v-(M.transpose*M) u v)/2) *
        (Real.sqrt ((1-x u)*(1-x v))+Real.sqrt (x u*x v)) ≤ 1-x u-x v := by
  obtain ⟨u,v,huv,heq,hne⟩ := middle_minor_sign e hcols
  let A := Real.sqrt (x u*x v)
  have hsq (X : M3) (n : V3) (r i : Fin 3)
      (hm : axialProjection X n i=realSign (e r i)*Real.sqrt (x i)) :
      (axialProjection X n i)^2=x i := by
    rw [hm,mul_pow,realSign_sq,one_mul,Real.sq_sqrt (hx0 i).le]
  have hprod (X : M3) (n : V3) (r : Fin 3)
      (hm : ∀ i, axialProjection X n i=realSign (e r i)*Real.sqrt (x i)) :
      axialProduct X n u v=if relativeSign e r u v then A else -A := by
    unfold axialProduct
    rw [hm u,hm v]
    calc
      _=(realSign (e r u)*realSign (e r v))*(Real.sqrt (x u)*Real.sqrt (x v)) := by ring
      _=_ := by
        rw [realSign_product,←Real.sqrt_mul (hx0 u).le]
        cases h : (e r u == e r v) <;> simp [h,relativeSign,A]
  have hsgL := hprod L nl 0 hmagL
  have hsgM := hprod M nm 1 hmagM
  have hsgH := hprod H nh 2 hmagH
  have hsign :
      (axialProduct L nl u v=A ∧ axialProduct M nm u v= -A ∧ axialProduct H nh u v=A) ∨
      (axialProduct L nl u v= -A ∧ axialProduct M nm u v=A ∧ axialProduct H nh u v= -A) := by
    cases h : relativeSign e 0 u v
    · have h2 : relativeSign e 2 u v=false := heq.symm.trans h
      have h1 : relativeSign e 1 u v=true := by cases hh : relativeSign e 1 u v <;> simp_all
      exact Or.inr ⟨by simpa [h] using hsgL,by simpa [h1] using hsgM,by simpa [h2] using hsgH⟩
    · have h2 : relativeSign e 2 u v=true := heq.symm.trans h
      have h1 : relativeSign e 1 u v=false := by cases hh : relativeSign e 1 u v <;> simp_all
      exact Or.inl ⟨by simpa [h] using hsgL,by simpa [h1] using hsgM,by simpa [h2] using hsgH⟩
  refine ⟨u,v,huv,?_⟩
  exact middle_minority_axial_gap L M H nl nm nh u v (x u) (x v)
    (hx0 u) (hx1 u) (hx0 v) (hx1 v) hnl hnm hnh hL hM hH
    (hsq L nl 0 u (hmagL u)) (hsq L nl 0 v (hmagL v))
    (hsq M nm 1 u (hmagM u)) (hsq M nm 1 v (hmagM v))
    (hsq H nh 2 u (hmagH u)) (hsq H nh 2 v (hmagH v))
    (hordL u v huv) (hordH u v huv) hsign

end D5.S3.Quantum.FourierCircuit.KramersPhysicalMinorityGap
