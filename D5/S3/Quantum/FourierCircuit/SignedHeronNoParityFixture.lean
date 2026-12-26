/- GID: D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim; result=D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchRefuted; claim=D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim
   digest: An exact physical sector fixture separates the local Heron relaxation from parity and global phase. -/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix

namespace D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture

def O : Matrix (Fin 4) (Fin 4) ℚ :=
  (1/10454:ℚ) • !![6583,5333,5603,2473;5843,1883,-6043,-5923;
                   2423,-6433,5683,-5453;5093,-5993,-3013,6193]

def a : ℚ := 4696828679225593299431/2983342904134934332224
def b : ℚ := 215855538550952796131/175490759066760843072
def d : ℚ := 820051174063793355757/526472277200282529216
def p : ℚ := 1159303475091000690435/5469461990914046275744
def q : ℚ := 61099792784571150015/321733058289061545632
def r : ℚ := 268304717470286689525/965199174867184636896
def D0 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,0,0,0;0,a,0,p;0,0,b,q;0,p,q,4-a-b]
def D1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![d,0,0,r;0,0,0,0;0,0,3-b,-q;r,0,-q,1+b-d]
def D2 : Matrix (Fin 4) (Fin 4) ℚ := (3:ℚ) • (1:Matrix (Fin 4) (Fin 4) ℚ)-D0-D1

def G0 := O.transpose*D0*O
def G1 := O.transpose*D1*O
def G2 := O.transpose*D2*O

theorem exactOrthogonal : O.transpose*O=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [O, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem unitDiagonals (i : Fin 4) : G0 i i=1 ∧ G1 i i=1 ∧ G2 i i=1 := by
  fin_cases i <;> norm_num [G0,G1,G2,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]

theorem noMatchedCoordinates (s : Fin 3) (i j : Fin 4) (h : i≠j) :
    (O s.castSucc i)^2 ≠ (O s.castSucc j)^2 := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | norm_num [O]

theorem positiveSchurComplements :
    0<a ∧ 0<b ∧ 0<4-a-b-p^2/a-q^2/b ∧
    0<d ∧ 0<3-b ∧ 0<1+b-d-r^2/d-q^2/(3-b) ∧
    0<3-d ∧ 0<3-a ∧ 0<a+d-2-r^2/(3-d)-p^2/(3-a) := by
  norm_num [a,b,d,p,q,r]

def signedSlack (x y z : ℚ) : ℚ :=
  let U := x^2+y^2+z^2
  12-12*U-U^2-48*|x*y*z|

set_option maxHeartbeats 1500000 in
theorem allStrictSigned :
    (7/5:ℚ) < signedSlack (G0 0 1) (G1 0 1) (G2 0 1) ∧
    (7/5:ℚ) < signedSlack (G0 0 2) (G1 0 2) (G2 0 2) ∧
    (7/5:ℚ) < signedSlack (G0 0 3) (G1 0 3) (G2 0 3) ∧
    (7/5:ℚ) < signedSlack (G0 1 2) (G1 1 2) (G2 1 2) ∧
    (7/5:ℚ) < signedSlack (G0 1 3) (G1 1 3) (G2 1 3) ∧
    (7/5:ℚ) < signedSlack (G0 2 3) (G1 2 3) (G2 2 3) := by
  norm_num [signedSlack,G0,G1,G2,D0,D1,D2,O,a,b,d,p,q,r,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

end D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.exactOrthogonal
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.unitDiagonals
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.noMatchedCoordinates
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.positiveSchurComplements
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.allStrictSigned


namespace D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
open scoped BigOperators

def diagFrame (s : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := ![D0,D1,D2] s
def frame (s : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := O.transpose*diagFrame s*O

private theorem reverseOrthogonal : O*O.transpose=1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp exactOrthogonal

private theorem arrow_kernel (a b c p q x y z : ℚ)
    (ha : 0<a) (hb : 0<b) (hs : 0<c-p^2/a-q^2/b)
    (h₀ : a*x+p*z=0) (h₁ : b*y+q*z=0) (h₂ : p*x+q*y+c*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hp : 0<a*b*(c-p^2/a-q^2/b) := mul_pos (mul_pos ha hb) hs
  have he : a*b*(c-p^2/a-q^2/b)=a*b*c-b*p^2-a*q^2 := by
    field_simp [ne_of_gt ha,ne_of_gt hb] <;> ring
  rw [he] at hp
  have hz : (a*b*c-b*p^2-a*q^2)*z=0 := by
    linear_combination a*b*h₂-b*p*h₀-a*q*h₁
  have hz' := (mul_eq_zero.mp hz).resolve_left hp.ne'
  subst z
  norm_num at h₀ h₁
  exact ⟨h₀.resolve_left ha.ne',h₁.resolve_left hb.ne',rfl⟩

private theorem arrow_nonneg (a b c p q x y z : ℚ)
    (ha : 0<a) (hb : 0<b) (hs : 0<c-p^2/a-q^2/b) :
    0≤a*x^2+b*y^2+c*z^2+2*p*x*z+2*q*y*z := by
  have he : a*x^2+b*y^2+c*z^2+2*p*x*z+2*q*y*z =
      a*(x+p/a*z)^2+b*(y+q/b*z)^2+(c-p^2/a-q^2/b)*z^2 := by
    field_simp [ha.ne',hb.ne'] <;> ring
  rw [he]
  positivity

private theorem diag_nonneg (s : Fin 3) (x : Fin 4→ℚ) :
    0≤x ⬝ᵥ (diagFrame s *ᵥ x) := by
  obtain ⟨ha,hb,hs₀,hd,hb',hs₁,hd',ha',hs₂⟩ := positiveSchurComplements
  fin_cases s
  · convert arrow_nonneg a b (4-a-b) p q (x 1) (x 2) (x 3) ha hb hs₀ using 1
    simp [diagFrame,D0,dotProduct,Matrix.mulVec,Fin.sum_univ_four] <;> ring
  · convert arrow_nonneg d (3-b) (1+b-d) r (-q) (x 0) (x 2) (x 3) hd hb' (by simpa [neg_sq] using hs₁) using 1
    simp [diagFrame,D1,dotProduct,Matrix.mulVec,Fin.sum_univ_four] <;> ring
  · have hsc : 0<(a+d-2)-(-r)^2/(3-d)-(-p)^2/(3-a) := by simpa [neg_sq] using hs₂
    convert arrow_nonneg (3-d) (3-a) (a+d-2) (-r) (-p) (x 0) (x 1) (x 3) hd' ha' hsc using 1
    simp [diagFrame,D2,D0,D1,dotProduct,Matrix.mulVec,Fin.sum_univ_four,Matrix.one_apply,smul_eq_mul] <;> ring

private theorem diag_kernel_support (s : Fin 3) (x : Fin 4→ℚ)
    (hx : diagFrame s *ᵥ x=0) :
    ∀ i, i≠s.castSucc → x i=0 := by
  obtain ⟨ha,hb,hs₀,hd,hb',hs₁,hd',ha',hs₂⟩ := positiveSchurComplements
  fin_cases s
  · have h₀ : a*x 1+p*x 3=0 := by simpa [diagFrame,D0,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 1
    have h₁ : b*x 2+q*x 3=0 := by simpa [diagFrame,D0,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 2
    have h₂ : p*x 1+q*x 2+(4-a-b)*x 3=0 := by simpa [diagFrame,D0,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 3
    obtain ⟨h1,h2,h3⟩ := arrow_kernel a b (4-a-b) p q _ _ _ ha hb hs₀ h₀ h₁ h₂
    intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | exact h1 | exact h2 | exact h3
  · have h₀ : d*x 0+r*x 3=0 := by simpa [diagFrame,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 0
    have h₁ : (3-b)*x 2+(-q)*x 3=0 := by simpa [diagFrame,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 2
    have h₂ : r*x 0+(-q)*x 2+(1+b-d)*x 3=0 := by simpa [diagFrame,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun hx 3
    have hsc : 0<(1+b-d)-r^2/d-(-q)^2/(3-b) := by simpa [neg_sq] using hs₁
    obtain ⟨h0,h2,h3⟩ := arrow_kernel d (3-b) (1+b-d) r (-q) _ _ _ hd hb' hsc h₀ h₁ h₂
    intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | exact h0 | exact h2 | exact h3
  · have h₀ : (3-d)*x 0+(-r)*x 3=0 := by
      have H := congrFun hx 0
      simp [diagFrame,D2,D0,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.one_apply,smul_eq_mul] at H
      linear_combination H
    have h₁ : (3-a)*x 1+(-p)*x 3=0 := by
      have H := congrFun hx 1
      simp [diagFrame,D2,D0,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.one_apply,smul_eq_mul] at H
      linear_combination H
    have h₂ : (-r)*x 0+(-p)*x 1+(a+d-2)*x 3=0 := by
      have H := congrFun hx 3
      simp [diagFrame,D2,D0,D1,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.one_apply,smul_eq_mul] at H
      linear_combination H
    have hsc : 0<(a+d-2)-(-r)^2/(3-d)-(-p)^2/(3-a) := by simpa [neg_sq] using hs₂
    obtain ⟨h0,h1,h3⟩ := arrow_kernel (3-d) (3-a) (a+d-2) (-r) (-p) _ _ _ hd' ha' hsc h₀ h₁ h₂
    intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | exact h0 | exact h1 | exact h3

private theorem diag_zero_col (s : Fin 3) :
    diagFrame s *ᵥ Pi.single s.castSucc (1:ℚ)=0 := by
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases s <;> fin_cases i <;> simp [diagFrame,D0,D1,D2,Matrix.col_apply,Matrix.one_apply,smul_eq_mul]

private theorem frame_nonnegative (s : Fin 3) (x : Fin 4→ℚ) :
    0≤x ⬝ᵥ (frame s *ᵥ x) := by
  unfold frame
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  exact diag_nonneg s (O *ᵥ x)

private theorem frame_kernel_coord (s : Fin 3) (x : Fin 4→ℚ)
    (hk : frame s *ᵥ x=0) :
    ∃ lam : ℚ, ∀ k : Fin 4, x k=O s.castSucc k*lam := by
  let y := O *ᵥ x
  have hy : diagFrame s *ᵥ y=0 := by
    have hh := congrArg (fun z => O *ᵥ z) hk
    simpa [frame,y,Matrix.mulVec_mulVec,←Matrix.mul_assoc,reverseOrthogonal] using hh
  have hs := diag_kernel_support s y hy
  have he : O.transpose *ᵥ y=x := by rw [show y=O*ᵥ x by rfl, Matrix.mulVec_mulVec,exactOrthogonal,Matrix.one_mulVec]
  have hcoord (k : Fin 4) : x k=O s.castSucc k*y s.castSucc := by
    rw [←he]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    rw [Finset.sum_eq_single s.castSucc]
    · intro l _ hl
      rw [hs l hl,mul_zero]
    · simp
  exact ⟨y s.castSucc,hcoord⟩

private theorem frame_no_equal_squares (s : Fin 3) (x : Fin 4→ℚ) (hx : x≠0)
    (hk : frame s *ᵥ x=0) (i j : Fin 4) (hij : i≠j) :
    (x i)^2≠(x j)^2 := by
  obtain ⟨lam,hcoord⟩ := frame_kernel_coord s x hk
  have hyn : lam≠0 := by
    intro h
    apply hx
    funext k
    rw [hcoord,h,mul_zero]
    rfl
  intro heq
  rw [hcoord i,hcoord j,mul_pow,mul_pow] at heq
  exact noMatchedCoordinates s i j hij (mul_right_cancel₀ (pow_ne_zero _ hyn) heq)

/-- The actual rational Gram fixture jointly has nonnegative quadratic forms,
unit diagonals, sum 3I and one nonzero null axis with no matching squared
coordinates. Every nonzero null vector fails every matched pair. All six
literal local signed slacks are simultaneously strict. This is a genuine
countermodel to the implication from these local Gram/Heron tests to a
matched null-line parity, not a complete MU phase realization. -/
theorem actual_fixture_local_not_matched :
    (∀ s i, frame s i i=1) ∧
    frame 0+frame 1+frame 2=(3:ℚ) • (1:Matrix (Fin 4) (Fin 4) ℚ) ∧
    (∀ s, (frame s).transpose=frame s) ∧
    (∀ s x, 0≤x ⬝ᵥ (frame s *ᵥ x)) ∧
    (∀ s, ∃ x : Fin 4→ℚ, x≠0 ∧ frame s *ᵥ x=0) ∧
    (∀ s x, x≠0 → frame s *ᵥ x=0 → ∀ i j, i≠j → (x i)^2≠(x j)^2) ∧
    (∀ i j : Fin 4, i<j→(7/5:ℚ)<signedSlack (frame 0 i j) (frame 1 i j) (frame 2 i j)) := by
  refine ⟨?_,?_,?_,frame_nonnegative,?_,frame_no_equal_squares,?_⟩
  · intro s i
    fin_cases s <;> first | exact (unitDiagonals i).1 | exact (unitDiagonals i).2.1 | exact (unitDiagonals i).2.2
  · change O.transpose*D0*O+O.transpose*D1*O+O.transpose*D2*O=_
    rw [←Matrix.add_mul,←Matrix.add_mul,←Matrix.mul_add,←Matrix.mul_add]
    have hD : D0+D1+D2=(3:ℚ) • (1:Matrix (Fin 4) (Fin 4) ℚ) := by unfold D2; abel
    rw [hD,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,exactOrthogonal]
  · intro s
    have hD : (diagFrame s).transpose=diagFrame s := by
      ext i j
      fin_cases s <;> fin_cases i <;> fin_cases j <;>
        simp [diagFrame,D0,D1,D2,Matrix.transpose_apply,Matrix.one_apply,smul_eq_mul]
    unfold frame
    simp [Matrix.transpose_mul,hD,Matrix.mul_assoc]
  · intro s
    let x := O.transpose *ᵥ Pi.single s.castSucc (1:ℚ)
    have hx : O*ᵥ x=Pi.single s.castSucc (1:ℚ) := by rw [show x=O.transpose*ᵥ _ by rfl,Matrix.mulVec_mulVec,reverseOrthogonal,Matrix.one_mulVec]
    refine ⟨x,?_,?_⟩
    · intro h
      rw [h,Matrix.mulVec_zero] at hx
      have H := congrFun hx s.castSucc
      simpa using H
    · unfold frame
      rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hx,diag_zero_col,Matrix.mulVec_zero]
  · intro i j hij
    rcases allStrictSigned with ⟨h01,h02,h03,h12,h13,h23⟩
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

/-- The precise local-to-matched claim tested in the historical fixture.
The kernel-span premise is the literal one-dimensional nullspace condition,
rather than relaxing to arbitrary singular Gram matrices. -/
def localMatchClaim : Prop :=
  ∀ G : Fin 3→Matrix (Fin 4) (Fin 4) ℚ,
    (∀ s i, G s i i=1) →
    G 0+G 1+G 2=(3:ℚ) • (1:Matrix (Fin 4) (Fin 4) ℚ) →
    (∀ s, (G s).transpose=G s) →
    (∀ s x, 0≤x ⬝ᵥ (G s *ᵥ x)) →
    (∀ s, ∃ v : Fin 4→ℚ, v≠0 ∧ G s *ᵥ v=0 ∧
      ∀ x, G s *ᵥ x=0 → ∃ lam : ℚ, x=lam • v) →
    (∀ i j : Fin 4, i<j→(7/5:ℚ)<signedSlack (G 0 i j) (G 1 i j) (G 2 i j)) →
    ∃ (s : Fin 3) (x : Fin 4→ℚ) (i j : Fin 4), x≠0 ∧ G s *ᵥ x=0 ∧ i≠j ∧ (x i)^2=(x j)^2

/-- The original exact Gram fixture refutes the preexisting local-to-matched
parity implication even with literal rank-one nullspaces. -/
theorem localMatchRefuted : ¬ localMatchClaim := by
  intro h
  rcases actual_fixture_local_not_matched with ⟨hd,hsum,hsym,hpos,hker,hno,hstrict⟩
  have hspan (s : Fin 3) : ∃ v : Fin 4→ℚ, v≠0 ∧ frame s *ᵥ v=0 ∧
      ∀ x, frame s *ᵥ x=0 → ∃ lam : ℚ, x=lam • v := by
    obtain ⟨v,hvn,hvk⟩ := hker s
    obtain ⟨μ,hμ⟩ := frame_kernel_coord s v hvk
    have hm : μ≠0 := by
      intro hz
      apply hvn
      funext i
      rw [hμ,hz,mul_zero]
      rfl
    refine ⟨v,hvn,hvk,?_⟩
    intro x hx
    obtain ⟨lam,hlam⟩ := frame_kernel_coord s x hx
    refine ⟨lam/μ,?_⟩
    funext i
    rw [hlam,Pi.smul_apply,smul_eq_mul,hμ]
    field_simp [hm] <;> ring
  obtain ⟨s,x,i,j,hx,hk,hij,hm⟩ := h frame hd hsum hsym hpos hspan hstrict
  exact (hno s x hx hk i j hij) hm

#print axioms actual_fixture_local_not_matched
#print axioms localMatchRefuted
end D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
