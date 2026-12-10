/- GID: D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: An exact physical sector fixture separates the local Heron relaxation from parity and global phase. -/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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
private def sign (s : Bool) (n : ℤ) : ℤ := if s then n else -n
private def diff (s0 s1 s2 r0 r1 r2 : Bool) : ℤ :=
  let k0 := sign s0 593
  let k1 := sign s1 676
  let k2 := sign s2 518
  let A := sign r0 440
  let B := sign r1 566
  let C := sign r2 670
  (644*44*298 - 644*k1*k2 - 44*k0*k2 - 298*k0*k1) -
    ((320*333-A*C)*(264*264-B*B)+(320*C+A*333)*(2*264*B))

theorem noReconciliation (s0 s1 s2 r0 r1 r2 : Bool) :
    diff s0 s1 s2 r0 r1 r2 % 733 ≠ 0 := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases r0 <;> cases r1 <;> cases r2 <;> decide

end D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
#print axioms D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.noReconciliation
