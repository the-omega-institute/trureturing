/- GID: D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal real Bloch Gram chord defect, quantitative projected residual inequality, and exclusion of coherent constant physical axial projections. -/
import D5.S3.Quantum.FourierCircuit.KramersTripleVandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix BigOperators

namespace D5.S3.Quantum.FourierCircuit.KramersPhysicalGramDefect
open KramersTripleVandermonde

abbrev V3 := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Literal projection of one physical Bloch axis onto three Hopf columns. -/
def axialProjection (X : M3) (n : V3) : V3 := X.transpose *ᵥ n

private theorem dot_self_nonneg (x : V3) : 0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private theorem gram_quadratic (X : M3) (v : V3) :
    v ⬝ᵥ (X.transpose * X) *ᵥ v = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]

private theorem chord_quadratic (L M H : M3) (t : ℝ) (v : V3)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H)) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
      (1-t)*((L *ᵥ v) ⬝ᵥ (L *ᵥ v))+t*((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) := by
  rw [← gram_quadratic M v,hg,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,gram_quadratic,gram_quadratic]
  rfl

private theorem residual_sq (X : M3) (n v : V3) :
    (n-X *ᵥ v) ⬝ᵥ (n-X *ᵥ v) =
      n ⬝ᵥ n - 2*(v ⬝ᵥ axialProjection X n)+(X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,axialProjection,
    Matrix.dotProduct_transpose_mulVec,dotProduct_comm (X *ᵥ v) n]
  ring

/-- Exact signed axial-projection defect for an actual real Gram pencil. -/
theorem physical_gram_defect (L M H : M3) (nl nm nh v : V3) (t : ℝ)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hl : nl ⬝ᵥ nl = 1) (hm : nm ⬝ᵥ nm = 1) (hh : nh ⬝ᵥ nh = 1)
    (hv : M *ᵥ v=nm) :
    (1-t)*((nl-L *ᵥ v) ⬝ᵥ (nl-L *ᵥ v))+
      t*((nh-H *ᵥ v) ⬝ᵥ (nh-H *ᵥ v)) =
      2*(v ⬝ᵥ (axialProjection M nm-((1-t) • axialProjection L nl+t • axialProjection H nh))) := by
  have hq := chord_quadratic L M H t v hg
  rw [hv,hm] at hq
  have hb : v ⬝ᵥ axialProjection M nm=1 := by
    rw [axialProjection,Matrix.dotProduct_transpose_mulVec,hv,hm]
  rw [residual_sq,residual_sq,hl,hh,dotProduct_sub,dotProduct_add,
    dotProduct_smul,dotProduct_smul,hb]
  change (1-t)*(1-2*(v ⬝ᵥ axialProjection L nl)+(L *ᵥ v) ⬝ᵥ (L *ᵥ v))+
    t*(1-2*(v ⬝ᵥ axialProjection H nh)+(H *ᵥ v) ⬝ᵥ (H *ᵥ v)) =
    2*(1-((1-t)*(v ⬝ᵥ axialProjection L nl)+t*(v ⬝ᵥ axialProjection H nh)))
  linear_combination -hq

private theorem unit_columns_projection_bound (X : M3) (r : V3)
    (hX : ∀ j, (fun i => X i j) ⬝ᵥ (fun i => X i j)=1) :
    axialProjection X r ⬝ᵥ axialProjection X r ≤ 3*(r ⬝ᵥ r) := by
  have hc (j : Fin 3) : (axialProjection X r j)^2 ≤ r ⬝ᵥ r := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin 3))
      (fun i => X i j) r
    simp only [pow_two] at h
    have hcol := hX j
    unfold dotProduct at hcol ⊢
    rw [hcol,one_mul] at h
    simpa [axialProjection,Matrix.mulVec,dotProduct,pow_two] using h
  unfold dotProduct
  simp only [Fin.sum_univ_three]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  unfold dotProduct at h0 h1 h2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  nlinarith only [h0,h1,h2]

private theorem weighted_difference (a b : V3) (t : ℝ) :
    t*(1-t)*((a-b) ⬝ᵥ (a-b)) ≤ t*(a ⬝ᵥ a)+(1-t)*(b ⬝ᵥ b) := by
  have hi (i : Fin 3) : t*(1-t)*(a i-b i)^2 ≤ t*(a i)^2+(1-t)*(b i)^2 := by
    nlinarith only [sq_nonneg (t*a i+(1-t)*b i)]
  unfold dotProduct
  simp only [Fin.sum_univ_three,Pi.sub_apply]
  nlinarith only [hi 0,hi 1,hi 2]

/-- The actual signed chord defect bounds the transported endpoint difference. -/
theorem physical_gram_defect_bound (L M H : M3) (nl nm nh v : V3) (t : ℝ)
    (ht : 0≤t) (ht' : t≤1)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hl : nl ⬝ᵥ nl = 1) (hm : nm ⬝ᵥ nm = 1) (hh : nh ⬝ᵥ nh = 1)
    (hv : M *ᵥ v=nm)
    (hL : ∀ j, (fun i => L i j) ⬝ᵥ (fun i => L i j)=1)
    (hH : ∀ j, (fun i => H i j) ⬝ᵥ (fun i => H i j)=1) :
    let e := axialProjection M nm-((1-t) • axialProjection L nl+t • axialProjection H nh)
    let d := axialProjection H nh-axialProjection L nl-(H.transpose*H-L.transpose*L) *ᵥ v
    t*(1-t)*(d ⬝ᵥ d) ≤ 6*(v ⬝ᵥ e) := by
  dsimp only
  let Rl := nl-L *ᵥ v
  let Rh := nh-H *ᵥ v
  have hd : axialProjection H Rh-axialProjection L Rl =
        axialProjection H nh-axialProjection L nl-(H.transpose*H-L.transpose*L) *ᵥ v := by
    simp only [Rl,Rh,axialProjection,Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.sub_mulVec]
    abel
  have h := weighted_difference (axialProjection H Rh) (axialProjection L Rl) t
  rw [hd] at h
  have hlb := unit_columns_projection_bound L Rl hL
  have hhb := unit_columns_projection_bound H Rh hH
  have hdef := physical_gram_defect L M H nl nm nh v t hg hl hm hh hv
  change (1-t)*(Rl ⬝ᵥ Rl)+t*(Rh ⬝ᵥ Rh)=_ at hdef
  nlinarith only [h,mul_le_mul_of_nonneg_left hhb ht,
    mul_le_mul_of_nonneg_left hlb (sub_nonneg.mpr ht'),hdef]

private theorem difference_det (L H : M3)
    (hdiag : ∀ i, (H.transpose*H-L.transpose*L) i i=0)
    (hpos : ∀ i j, i≠j → 0<(H.transpose*H-L.transpose*L) i j) :
    (H.transpose*H-L.transpose*L).det≠0 := by
  let D := H.transpose*H-L.transpose*L
  change ∀ i, D i i=0 at hdiag
  change ∀ i j, i≠j → 0<D i j at hpos
  change D.det≠0
  have hsym : D.transpose=D := by simp [D,Matrix.transpose_sub,Matrix.transpose_mul]
  have hs (i j : Fin 3) : D i j=D j i := by
    have h := congrArg (fun A : M3 => A j i) hsym
    exact h
  have hd : D.det=2*D 0 1*D 0 2*D 1 2 := by
    rw [Matrix.det_fin_three,hdiag 0,hdiag 1,hdiag 2,hs 1 0,hs 2 0,hs 2 1]
    ring
  rw [hd]
  exact (mul_pos (mul_pos (mul_pos (by norm_num) (hpos 0 1 (by decide)))
    (hpos 0 2 (by decide))) (hpos 1 2 (by decide))).ne'

private theorem middle_frame_unit (L M H : M3) (t : ℝ) (ht : 0<t) (ht' : t<1)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hdiag : ∀ i, (H.transpose*H-L.transpose*L) i i=0)
    (hpos : ∀ i j, i≠j → 0<(H.transpose*H-L.transpose*L) i j) : IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  let v := x-y
  have hm : M *ᵥ v=0 := by simp [v,Matrix.mulVec_sub,hxy]
  have hq := chord_quadratic L M H t v hg
  rw [hm,zero_dotProduct] at hq
  have hl : (L *ᵥ v) ⬝ᵥ (L *ᵥ v)=0 := by
    nlinarith only [hq,dot_self_nonneg (L *ᵥ v),dot_self_nonneg (H *ᵥ v),
      mul_nonneg ht.le (dot_self_nonneg (H *ᵥ v)),sub_pos.mpr ht']
  have hh : (H *ᵥ v) ⬝ᵥ (H *ᵥ v)=0 := by
    nlinarith only [hq,hl,ht,dot_self_nonneg (H *ᵥ v)]
  have hvL := dotProduct_self_eq_zero.mp hl
  have hvH := dotProduct_self_eq_zero.mp hh
  have hD : (H.transpose*H-L.transpose*L) *ᵥ v=0 := by
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hvL,hvH]
    simp
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (difference_det L H hdiag hpos)))
  have hv : v=0 := hinj (by simpa using hD)
  exact sub_eq_zero.mp hv

/-- Physically coherent constant signed projections cannot occur on an actual
strict Gram pencil. Middle invertibility is derived from the real matrices,
not assumed, and the unit orientation is the actual nonzero witness. -/
private theorem constant_projection_impossible_of_difference (L M H : M3) (nl nm nh : V3) (t : ℝ)
    (ht : 0<t) (ht' : t<1)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hdiag : ∀ i, (H.transpose*H-L.transpose*L) i i=0)
    (hpos : ∀ i j, i≠j → 0<(H.transpose*H-L.transpose*L) i j)
    (hl : nl ⬝ᵥ nl = 1) (hm : nm ⬝ᵥ nm = 1) (hh : nh ⬝ᵥ nh = 1)
    (hconstL : axialProjection L nl=axialProjection M nm)
    (hconstH : axialProjection H nh=axialProjection M nm) : False := by
  have hunit := middle_frame_unit L M H t ht ht' hg hdiag hpos
  let v := M⁻¹ *ᵥ nm
  have hv : M *ᵥ v=nm := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)]
    simp
  have hdef := physical_gram_defect L M H nl nm nh v t hg hl hm hh hv
  have he : axialProjection M nm-((1-t) • axialProjection L nl+t • axialProjection H nh)=0 := by
    rw [hconstL,hconstH,← add_smul]
    ring_nf
    simp
  rw [he,dotProduct_zero,mul_zero] at hdef
  have hrL : (nl-L *ᵥ v) ⬝ᵥ (nl-L *ᵥ v)=0 := by
    nlinarith only [hdef,dot_self_nonneg (nl-L *ᵥ v),dot_self_nonneg (nh-H *ᵥ v),
      mul_nonneg ht.le (dot_self_nonneg (nh-H *ᵥ v)),sub_pos.mpr ht']
  have hrH : (nh-H *ᵥ v) ⬝ᵥ (nh-H *ᵥ v)=0 := by
    nlinarith only [hdef,hrL,ht,dot_self_nonneg (nh-H *ᵥ v)]
  have hvL := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hrL)
  have hvH := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hrH)
  have hD : (H.transpose*H-L.transpose*L) *ᵥ v=0 := by
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,←hvH,←hvL]
    change axialProjection H nh-axialProjection L nl=0
    rw [hconstH,hconstL,sub_self]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (difference_det L H hdiag hpos)))
  have hv0 : v=0 := hinj (by simpa using hD)
  rw [hv0,Matrix.mulVec_zero] at hv
  rw [←hv,zero_dotProduct] at hm
  norm_num at hm

private theorem positive_profile_difference (x y z t : ℝ) (ht : 0<t) (ht' : t<1)
    (hchord : y=(1-t)*x+t*z)
    (hdisc : vandermonde x y z>0) : x<z := by
  by_contra! hn
  have h0 : 0≤x-y := by
    rw [hchord]
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hn)]
  have h1 : 0≤y-z := by
    rw [hchord]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hn)]
  have h2 : z-x≤0 := sub_nonpos.mpr hn
  unfold vandermonde at hdisc
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h1) h2)) hdisc

/-- The actual positive oriented component-profile Vandermondes on the
three off-diagonal Hopf pairs imply a strict endpoint Gram difference,
and hence exclude a coherent constant signed physical axial projection.
The sign is that of the stored low-middle-high row order. -/
theorem constant_projection_impossible (L M H : M3) (nl nm nh : V3) (t : ℝ)
    (ht : 0<t) (ht' : t<1)
    (hg : M.transpose*M=(1-t) • (L.transpose*L)+t • (H.transpose*H))
    (hL : ∀ j, (fun i => L i j) ⬝ᵥ (fun i => L i j)=1)
    (hH : ∀ j, (fun i => H i j) ⬝ᵥ (fun i => H i j)=1)
    (hdisc : ∀ i j, i≠j →
      vandermonde ((1+(L.transpose*L) i j)/2)
        ((1+(M.transpose*M) i j)/2) ((1+(H.transpose*H) i j)/2)>0)
    (hl : nl ⬝ᵥ nl = 1) (hm : nm ⬝ᵥ nm = 1) (hh : nh ⬝ᵥ nh = 1)
    (hconstL : axialProjection L nl=axialProjection M nm)
    (hconstH : axialProjection H nh=axialProjection M nm) : False := by
  have hdiag : ∀ i, (H.transpose*H-L.transpose*L) i i=0 := by
    intro i
    rw [Matrix.sub_apply]
    change ((fun k => H k i) ⬝ᵥ (fun k => H k i)) -
      ((fun k => L k i) ⬝ᵥ (fun k => L k i))=0
    rw [hH i,hL i,sub_self]
  have hpos : ∀ i j, i≠j → 0<(H.transpose*H-L.transpose*L) i j := by
    intro i j hij
    have hv := congrArg (fun A : M3 => A i j) hg
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hv
    have hchord : (1+(M.transpose*M) i j)/2 =
        (1-t)*((1+(L.transpose*L) i j)/2)+t*((1+(H.transpose*H) i j)/2) := by
      linear_combination hv/2
    have hp := positive_profile_difference _ _ _ t ht ht' hchord (hdisc i j hij)
    rw [Matrix.sub_apply]
    linarith only [hp]
  exact constant_projection_impossible_of_difference L M H nl nm nh t ht ht' hg hdiag hpos
    hl hm hh hconstL hconstH

end D5.S3.Quantum.FourierCircuit.KramersPhysicalGramDefect
