/- GID: D5/S3/Quantum/FourierCircuit/QuantitativeComplementBargmann
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/QuantitativeComplementBargmann
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Quantitative relative Bargmann obstruction from literal near-tetrahedral cyclic overlaps and the plus Gram determinant bound. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.QuantitativeComplementBargmann

private theorem mul3_lower (x u v w : ℝ) (hx : 0≤x)
    (hu : x≤u) (hv : x≤v) (hw : x≤w) :
    x*x*x≤u*v*w := by
  have hu0 := le_trans hx hu
  have hv0 := le_trans hx hv
  calc
    x*x*x ≤ u*v*x := mul_le_mul_of_nonneg_right (mul_le_mul hu hv hx hu0) hx
    _ ≤ u*v*w := mul_le_mul_of_nonneg_left hw (mul_nonneg hu0 hv0)

/-- The actual oriented arrays from the three prior matched plus/minus
triangles cannot satisfy their cross-phase gates with the indicated
near-tetrahedral masses and Gram determinant bounds. The displayed
Gram expressions are the literal unit-diagonal Hermitian determinant
expansions. The four-sector projection argument establishing these
bounds is separate written geometry. -/
theorem near_tetrahedral_gram_cycles_impossible (a b : Fin 3 → ℂ) (e : Fin 3 → ℝ)
    (he : ∀ i, 0≤e i ∧ e i≤1/50)
    (ha : ∀ i, Complex.normSq (a i)=1/3-e i)
    (hb : ∀ i, Complex.normSq (b i)=1/3+e i)
    (hPlus : 0≤1-Complex.normSq (a 0)-Complex.normSq (a 1)-Complex.normSq (a 2)+
        2*(a 0*a 1*a 2).re ∧
      (1-Complex.normSq (a 0)-Complex.normSq (a 1)-Complex.normSq (a 2)+
        2*(a 0*a 1*a 2).re)-(e 0+e 1+e 2)≤83/250)
    (hMinus : 1-Complex.normSq (b 0)-Complex.normSq (b 1)-Complex.normSq (b 2)+
      2*(b 0*b 1*b 2).re=0)
    (hCross : ∀ i, (a i*conj (b i)).re=0) : False := by
  let A := a 0*a 1*a 2
  let B := b 0*b 1*b 2
  obtain ⟨hP0,hP1⟩ := hPlus
  rw [ha 0,ha 1,ha 2] at hP0 hP1
  rw [hb 0,hb 1,hb 2] at hMinus
  change 0≤1-(1/3-e 0)-(1/3-e 1)-(1/3-e 2)+2*A.re at hP0
  change (1-(1/3-e 0)-(1/3-e 1)-(1/3-e 2)+2*A.re)-
    (e 0+e 1+e 2)≤83/250 at hP1
  change 1-(1/3+e 0)-(1/3+e 1)-(1/3+e 2)+2*B.re=0 at hMinus
  have hAup : A.re≤83/500 := by linarith only [hP1]
  have hAlo : -(83:ℝ)/500≤A.re := by
    linarith only [hP0,(he 0).2,(he 1).2,(he 2).2]
  have hBup : B.re≤3/100 := by
    linarith only [hMinus,(he 0).2,(he 1).2,(he 2).2]
  have hBlo : -(3:ℝ)/100≤B.re := by
    linarith only [hMinus,(he 0).1,(he 1).1,(he 2).1]
  have hAsq : A.re^2≤((83:ℝ)/500)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hAlo) (sub_nonneg.mpr hAup)]
  have hBsq : B.re^2≤((3:ℝ)/100)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBlo) (sub_nonneg.mpr hBup)]
  have hAn : ((47:ℝ)/150)^3≤Complex.normSq A := by
    change _≤Complex.normSq (a 0*a 1*a 2)
    rw [Complex.normSq_mul,Complex.normSq_mul,ha 0,ha 1,ha 2]
    rw [pow_succ,pow_two]
    exact mul3_lower _ _ _ _ (by norm_num)
      (by linarith [(he 0).2]) (by linarith [(he 1).2]) (by linarith [(he 2).2])
  have hBn : (1:ℝ)/27≤Complex.normSq B := by
    change _≤Complex.normSq (b 0*b 1*b 2)
    rw [Complex.normSq_mul,Complex.normSq_mul,hb 0,hb 1,hb 2,
      show (1:ℝ)/27=(1/3)*(1/3)*(1/3) by norm_num]
    exact mul3_lower _ _ _ _ (by norm_num)
      (by linarith [(he 0).1]) (by linarith [(he 1).1]) (by linarith [(he 2).1])
  have hAi : (3:ℝ)/1000<A.im^2 := by
    rw [Complex.normSq_apply] at hAn
    nlinarith only [hAn,hAsq]
  have hBi : (1:ℝ)/30<B.im^2 := by
    rw [Complex.normSq_apply] at hBn
    nlinarith only [hBn,hBsq]
  let x := a 0*conj (b 0)
  let y := a 1*conj (b 1)
  let z := a 2*conj (b 2)
  have hx : x.re=0 := hCross 0
  have hy : y.re=0 := hCross 1
  have hz : z.re=0 := hCross 2
  have hProd : x*y*z=A*conj B := by
    dsimp [x,y,z,A,B]
    simp only [map_mul]
    ring
  have hP : (x*y*z).re=0 := by
    simp [Complex.mul_re,Complex.mul_im,hx,hy,hz]
  rw [hProd] at hP
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hP
  have hRel : A.re*B.re= -(A.im*B.im) := by nlinarith only [hP]
  have hSq : A.re^2*B.re^2=A.im^2*B.im^2 := by
    calc
      A.re^2*B.re^2=(A.re*B.re)^2 := by ring
      _= (-(A.im*B.im))^2 := by rw [hRel]
      _= A.im^2*B.im^2 := by ring
  have hUpper := mul_le_mul hAsq hBsq (sq_nonneg B.re) (sq_nonneg ((83:ℝ)/500))
  have hLower : (1:ℝ)/10000<A.im^2*B.im^2 := by
    calc
      (1:ℝ)/10000=(3/1000)*(1/30) := by norm_num
      _ < A.im^2*(1/30) := mul_lt_mul_of_pos_right hAi (by norm_num)
      _ < A.im^2*B.im^2 := mul_lt_mul_of_pos_left hBi (by linarith only [hAi])
  nlinarith only [hSq,hUpper,hLower]

#print axioms near_tetrahedral_gram_cycles_impossible
end D5.S3.Quantum.FourierCircuit.QuantitativeComplementBargmann
