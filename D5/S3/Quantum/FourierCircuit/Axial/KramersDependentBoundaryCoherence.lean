/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersDependentBoundaryCoherence
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersDependentBoundaryCoherence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact reflection-plane width table contradicts actual limiting four-face variance coherence. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersDependentBoundaryCoherence

private def sumS (a b c d : ℝ) : ℝ := a*d+b*c
private def diffS (a b c d : ℝ) : ℝ := b*c-a*d

private theorem sum_diff_product (a b c d : ℝ) (ha : a^2+b^2=1) (hb : c^2+d^2=1) :
    sumS a b c d * diffS a b c d = b^2-d^2 := by
  unfold sumS diffS
  linear_combination b^2*hb-d^2*ha

private theorem collinear_unit_sign (a b c d : ℝ) (ha : a^2+b^2=1) (hb : c^2+d^2=1)
    (h : diffS a b c d=0) : (a=c ∧ b=d) ∨ (a= -c ∧ b= -d) := by
  have he : (a*c+b*d)^2+(diffS a b c d)^2=(a^2+b^2)*(c^2+d^2) := by
    unfold diffS; ring
  rw [h,ha,hb] at he
  have hf : (a*c+b*d-1)*(a*c+b*d+1)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hf with hh|hh
  · left
    have hq : (a-c)^2+(b-d)^2=0 := by nlinarith only [ha,hb,hh]
    constructor
    · nlinarith only [hq,sq_nonneg (b-d),sq_nonneg (a-c)]
    · nlinarith only [hq,sq_nonneg (b-d),sq_nonneg (a-c)]
  · right
    have hq : (a+c)^2+(b+d)^2=0 := by nlinarith only [ha,hb,hh]
    constructor
    · nlinarith only [hq,sq_nonneg (b+d),sq_nonneg (a+c)]
    · nlinarith only [hq,sq_nonneg (b+d),sq_nonneg (a+c)]

private theorem sum_sq_collinear_right (a b c d e f : ℝ)
    (hb : c^2+d^2=1) (hc : e^2+f^2=1) (h : diffS c d e f=0) :
    (sumS a b c d)^2=(sumS a b e f)^2 := by
  rcases collinear_unit_sign c d e f hb hc h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2]; unfold sumS; ring

private theorem three_equal_distances (x y z : ℝ)
    (h1 : (x-y)^2=(x-z)^2) (h2 : (x-y)^2=(y-z)^2) :
    x=y ∧ y=z := by
  have hh : (z-y)*(2*x-y-z)=0 := by linear_combination h1
  rcases mul_eq_zero.mp hh with h|h
  · have he : z=y := by linarith
    rw [he] at h2
    constructor <;> nlinarith only [h2,he,sq_nonneg (x-y)]
  · have hq : (y-z)^2=0 := by
      linear_combination (1/3:ℝ)*(2*x-3*y+z)*h-(4/3:ℝ)*h2
    constructor <;> nlinarith only [hq,h,sq_nonneg (y-z)]

private theorem no_plane_pattern (a b c d e f : ℝ)
    (ha : a^2+b^2=1) (hb : c^2+d^2=1) (hc : e^2+f^2=1) :
    let A:=sumS a b c d; let B:=sumS a b e f; let C:=sumS c d e f
    let X:=diffS a b c d; let Y:=diffS a b e f; let Z:=diffS c d e f
    (A*B≠0 ∨ A*C≠0 ∨ B*C≠0) →
    (X*C≠0 ∨ Y*C≠0 ∨ X*Y≠0) →
    C^4*(B^2*Y^2-A^2*X^2)=0 →
    B^4*(C^2*Z^2-A^2*X^2)=0 →
    A^4*(C^2*Z^2-B^2*Y^2)=0 → False := by
  dsimp only
  let A:=sumS a b c d; let B:=sumS a b e f; let C:=sumS c d e f
  let X:=diffS a b c d; let Y:=diffS a b e f; let Z:=diffS c d e f
  intro h0 h1 h2 h3 h4
  change A*B≠0 ∨ A*C≠0 ∨ B*C≠0 at h0
  change X*C≠0 ∨ Y*C≠0 ∨ X*Y≠0 at h1
  change C^4*(B^2*Y^2-A^2*X^2)=0 at h2
  change B^4*(C^2*Z^2-A^2*X^2)=0 at h3
  change A^4*(C^2*Z^2-B^2*Y^2)=0 at h4
  by_cases hA : A=0
  · have hB : B≠0 := by intro h; simp [hA,h] at h0
    have hC : C≠0 := by intro h; simp [hA,h] at h0
    have hh := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 4 hB)
    have hp : C^2*Z^2=0 := by simpa [hA] using hh
    have hZ : Z=0 := by
      by_contra hz
      exact (mul_ne_zero (pow_ne_zero 2 hC) (pow_ne_zero 2 hz)) hp
    have he : A^2=B^2 := sum_sq_collinear_right a b c d e f hb hc hZ
    exact hB (by nlinarith only [he,hA,sq_nonneg B])
  · by_cases hB : B=0
    · have hC : C≠0 := by intro h; simp [hB,h] at h0
      have hh := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 4 hC)
      have hp : A^2*X^2=0 := by rw [hB] at hh; nlinarith only [hh]
      have hX : X=0 := by
        by_contra hx
        exact (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hx)) hp
      have he := sum_sq_collinear_right e f a b c d ha hb hX
      change (sumS e f a b)^2=(sumS e f c d)^2 at he
      have he' : B^2=C^2 := by dsimp [B,C,sumS] at *; nlinarith only [he]
      exact hC (by nlinarith only [he',hB,sq_nonneg C])
    · by_cases hC : C=0
      · have hh := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 4 hB)
        have hp : A^2*X^2=0 := by rw [hC] at hh; nlinarith only [hh]
        have hX : X=0 := by
          by_contra hx
          exact (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hx)) hp
        have he := sum_sq_collinear_right e f a b c d ha hb hX
        have he' : B^2=C^2 := by dsimp [B,C,sumS] at *; nlinarith only [he]
        exact hB (by nlinarith only [he',hC,sq_nonneg B])
      · have he1 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 4 hC)
        have he2 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 4 hB)
        have hp1 : B^2*Y^2=A^2*X^2 := sub_eq_zero.mp he1
        have hp2 : C^2*Z^2=A^2*X^2 := sub_eq_zero.mp he2
        have hAX : A*X=b^2-d^2 := sum_diff_product a b c d ha hb
        have hBY : B*Y=b^2-f^2 := sum_diff_product a b e f ha hc
        have hCZ : C*Z=d^2-f^2 := sum_diff_product c d e f hb hc
        rw [←mul_pow,←mul_pow,hBY,hAX] at hp1
        rw [←mul_pow,←mul_pow,hCZ,hAX] at hp2
        obtain ⟨hd,hf⟩ := three_equal_distances (b^2) (d^2) (f^2) hp1.symm hp2.symm
        have hX : X=0 := (mul_eq_zero.mp (by rw [hAX,hd,sub_self])).resolve_left hA
        have hY : Y=0 := (mul_eq_zero.mp (by rw [hBY,hd,hf,sub_self])).resolve_left hB
        simp [hX,hY] at h1

/-- Exact variance table, indexed by anchor i and the omitted anchor j. -/
def boundaryVariance (a b c d e f : ℝ) (i j : Fin 4) : ℝ :=
  let A:=sumS a b c d; let B:=sumS a b e f; let C:=sumS c d e f
  let X:=diffS a b c d; let Y:=diffS a b e f; let Z:=diffS c d e f
  if i=0 then
    if j=1 then 3/8*(A*B)^2 else if j=2 then 3/8*(A*C)^2 else if j=3 then 3/8*(B*C)^2 else 0
  else if i=1 then
    if j=0 then 3/8*(X*Y)^2 else if j=2 then 3/8*(Y*C)^2 else if j=3 then 3/8*(X*C)^2 else 0
  else if i=2 then
    if j=0 then 3/8*(X*Z)^2 else if j=1 then 3/8*(Z*B)^2 else if j=3 then 3/8*(X*B)^2 else 0
  else
    if j=0 then 3/8*(Y*Z)^2 else if j=1 then 3/8*(Z*A)^2 else if j=2 then 3/8*(Y*A)^2 else 0

/-- The complete actual reflection-plane limiting variance table cannot
satisfy common intrinsic face-scale coherence if the first two anchors
each retain at least one nonconstant profile. -/
theorem reflection_boundary_variance_obstruction (a b c d e f : ℝ)
    (ha : a^2+b^2=1) (hb : c^2+d^2=1) (hc : e^2+f^2=1)
    (V : Fin 4 → Fin 4 → ℝ)
    (hV : V=boundaryVariance a b c d e f)
    (hcoh1 : V 0 3*V 1 2=V 0 2*V 1 3)
    (hcoh2 : V 0 3*V 2 1=V 0 1*V 2 3)
    (hcoh3 : V 0 2*V 3 1=V 0 1*V 3 2)
    (hn0 : 0<V 0 1 ∨ 0<V 0 2 ∨ 0<V 0 3)
    (hn1 : 0<V 1 0 ∨ 0<V 1 2 ∨ 0<V 1 3) : False := by
  subst V
  norm_num [boundaryVariance] at hcoh1 hcoh2 hcoh3 hn0 hn1
  apply no_plane_pattern a b c d e f ha hb hc
  · rcases hn0 with h|h|h
    · left; intro hz; rw [hz] at h; norm_num at h
    · right; left; intro hz; rw [hz] at h; norm_num at h
    · right; right; intro hz; rw [hz] at h; norm_num at h
  · rcases hn1 with h|h|h
    · right; right; intro hz; rw [hz] at h; norm_num at h
    · right; left; intro hz; rw [hz] at h; norm_num at h
    · left; intro hz; rw [hz] at h; norm_num at h
  · linear_combination 64/9*hcoh1
  · linear_combination 64/9*hcoh2
  · linear_combination 64/9*hcoh3

#print axioms reflection_boundary_variance_obstruction

private def gramEdgeVariance (a b c d e f : ℝ) : ℝ :=
  (1/6)*(3/2*((a*e+b*f)*(c*e+d*f)-(a*c+b*d)))^2

private theorem gram_edge_variance_eq (a b c d e f : ℝ) (h : e^2+f^2=1) :
    gramEdgeVariance a b c d e f=3/8*((diffS a b e f)*(diffS c d e f))^2 := by
  have hdot : (a*e+b*f)*(c*e+d*f)-(a*c+b*d)=
      -(diffS a b e f)*(diffS c d e f) := by
    unfold diffS
    linear_combination (a*c+b*d)*h
  rw [gramEdgeVariance,hdot]
  ring

/-- Actual plane-dot variance from the six reflection-related edge directions,
rather than an assumed trigonometric width table. For each distinct anchor
and omitted label it uses its two incident edge vectors and their opposite
edge. -/
def reflectionGramVariance (a b c d e f : ℝ) (i j : Fin 4) : ℝ :=
  if i=0 then
    if j=1 then gramEdgeVariance c d e f a (-b)
    else if j=2 then gramEdgeVariance a b e f c (-d)
    else if j=3 then gramEdgeVariance a b c d e (-f) else 0
  else if i=1 then
    if j=0 then gramEdgeVariance e (-f) c (-d) a (-b)
    else if j=2 then gramEdgeVariance a b c (-d) e f
    else if j=3 then gramEdgeVariance a b e (-f) c d else 0
  else if i=2 then
    if j=0 then gramEdgeVariance e (-f) a (-b) c (-d)
    else if j=1 then gramEdgeVariance c d a (-b) e f
    else if j=3 then gramEdgeVariance c d e (-f) a b else 0
  else
    if j=0 then gramEdgeVariance c (-d) a (-b) e (-f)
    else if j=1 then gramEdgeVariance e f a (-b) c d
    else if j=2 then gramEdgeVariance e f c (-d) a b else 0

/-- The actual reflection-plane dot formula has exactly the explicit twelve
variance entries used in the coherence contradiction. -/
theorem reflection_gram_variance_table (a b c d e f : ℝ)
    (ha : a^2+b^2=1) (hb : c^2+d^2=1) (hc : e^2+f^2=1) :
    reflectionGramVariance a b c d e f=boundaryVariance a b c d e f := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [reflectionGramVariance,boundaryVariance]
  all_goals
    rw [gram_edge_variance_eq]
    · simp only [diffS,sumS]; ring
    · nlinarith only [ha,hb,hc]

/-- Direct geometric consumer: the actual reflection-related six edge
directions and their computed dot variances cannot meet common face-scale
coherence and nonconstant-profile conditions. -/
theorem actual_reflection_boundary_dot_obstruction (a b c d e f : ℝ)
    (ha : a^2+b^2=1) (hb : c^2+d^2=1) (hc : e^2+f^2=1)
    (V : Fin 4 → Fin 4 → ℝ)
    (hV : V=reflectionGramVariance a b c d e f)
    (hcoh1 : V 0 3*V 1 2=V 0 2*V 1 3)
    (hcoh2 : V 0 3*V 2 1=V 0 1*V 2 3)
    (hcoh3 : V 0 2*V 3 1=V 0 1*V 3 2)
    (hn0 : 0<V 0 1 ∨ 0<V 0 2 ∨ 0<V 0 3)
    (hn1 : 0<V 1 0 ∨ 0<V 1 2 ∨ 0<V 1 3) : False :=
  reflection_boundary_variance_obstruction a b c d e f ha hb hc V
    (hV.trans (reflection_gram_variance_table a b c d e f ha hb hc))
    hcoh1 hcoh2 hcoh3 hn0 hn1

#print axioms reflection_gram_variance_table
#print axioms actual_reflection_boundary_dot_obstruction

end D5.S3.Quantum.FourierCircuit.Axial.KramersDependentBoundaryCoherence
