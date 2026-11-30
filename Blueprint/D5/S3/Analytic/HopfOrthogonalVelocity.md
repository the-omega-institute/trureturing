The real module uses Mathlib real quaternions, their Euclidean inner product, their norm, and HasDerivAt along arbitrary differentiable paths. Body coordinates of a tangent vector at a unit q are q times the pure quaternion (0,a,b,c). The formal equivalence classifies these body-coordinate velocities at a common q; independent fiber translations and the example of piecing together entire paths are explained in the cited geometric note. The strict integer module checks the algebra behind the same formula with native Omega quaternions. [Public kernel certificate](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265745211).

## Hopf differential and the orthogonality of equal-speed lifts

Fix $H(q)=qi\bar q$ with the ordinary unit round metrics. Write an aligned tangent vector at a unit quaternion $q$ as $v=q(ai+bj+ck)$. Its image derivative is $q(2cj-2bk)\bar q$. Thus replacing $a$ by $-a$ preserves both the spinor speed and the projected velocity. For the resulting aligned velocity $w$, the pointwise identity is
$$
2\langle v,w\rangle=\lVert dH_q(v)\rVert^2-2\lVert v\rVert^2.
$$
The two distinct positive-speed branches are orthogonal precisely when the projected speed is $\sqrt2$ times the spinor speed. For prescribed projected velocity and spinor speed the horizontal coefficients $b,c$ are fixed, and the two choices of vertical coefficient coincide at $a=0$. [Source proof with the fiber alignment and Clifford-torus example](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265637752) · [Unit conventions and Hopf model in Chapter 38.18](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md)

The strict certificate uses the native Hamilton product, conjugation, four-coordinate dot product, squared norm and integer polynomial soundness theorem. It verifies the linear term of the quadratic map for arbitrary integer $q,a,b,c$, the invariance of that term and the spinor speed under vertical reflection, and the inner-product and orthogonality identities at $q\cdot q=1$. The integral linear-term identity is homogeneous and can be used after clearing rational coordinate denominators. The real formalization additionally differentiates arbitrary differentiable real-parameter quaternion paths and classifies equal-speed lifts in body coordinates. The mathematics uses ordinary Hamilton quaternions. Choosing a positive critical-line ordinate to time a path, identifying measurement frequencies with experimental signals, and assigning physical dynamics to spinor histories require separate inputs. [Published integer quaternion operations](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/Quaternion.lean)

The strict code compiled on Lean 4.35.0 against OmegaMath v0.2.1 and passed independent kernel replay. The following commands reproduce the seven individual axiom reports.
<details><summary>Strict certificate, replay commands and per-declaration audit</summary>

Save the source as `HopfSpeed.lean`. Its SHA-256 is `19a8befeea36af110947a9c16b8af35f3d61e40d9a6f1f21100cb4b22985eaee`. Set `STRICT_LIB` to the pinned release directory containing the compiled OmegaInit and OmegaMath modules.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o HopfSpeed.olean HopfSpeed.lean
leanchecker HopfSpeed
cat > Audit.lean <<'LEAN'
module
prelude
import all HopfSpeed
#print axioms Omega.HopfSpeed.tangent_linear_term
#print axioms Omega.HopfSpeed.reflected_linear_term
#print axioms Omega.HopfSpeed.reflected_speed
#print axioms Omega.HopfSpeed.body_dot
#print axioms Omega.HopfSpeed.projected_speed
#print axioms Omega.HopfSpeed.aligned_dot
#print axioms Omega.HopfSpeed.orthogonal_iff
LEAN
lean Audit.lean
```

```text
'Omega.HopfSpeed.tangent_linear_term' depends on axioms: [propext]
'Omega.HopfSpeed.reflected_linear_term' depends on axioms: [propext]
'Omega.HopfSpeed.reflected_speed' depends on axioms: [propext]
'Omega.HopfSpeed.body_dot' depends on axioms: [propext, Quot.sound]
'Omega.HopfSpeed.projected_speed' depends on axioms: [propext, Quot.sound]
'Omega.HopfSpeed.aligned_dot' depends on axioms: [propext, Quot.sound]
'Omega.HopfSpeed.orthogonal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaInit.Data.Int.Order

noncomputable section
@[expose] public section
namespace Omega.HopfSpeed
open Quaternion.Polynomial

def axis : Quaternion := ⟨Int.zero,Int.one,Int.zero,Int.zero⟩
def tangent (a b c : Int) : Quaternion := ⟨Int.zero,a,b,c⟩
def horizontal (b c : Int) : Quaternion := ⟨Int.zero,Int.zero,c.add c,(b.add b).neg⟩

/-- Linear term of the Hamilton polynomial q ↦ q i conjugate(q). -/
def linearTerm (q v : Quaternion) : Quaternion :=
  ((v.mul axis).mul q.conj).add ((q.mul axis).mul v.conj)

private def coordSum (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w,a.x.add b.x,a.y.add b.y,a.z.add b.z⟩

private def vals (q : Quaternion) (a b c : Int) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z (.cons a (.cons b (.cons c .nil))))))

theorem tangent_linear_term (q : Quaternion) (a b c : Int) :
    linearTerm q (q.mul (tangent a b c)) = (q.mul (horizontal b c)).mul q.conj :=
  let Q := Coordinates.variables 0
  let A : Coordinates := ⟨.zero,.var 4,.var 5,.var 6⟩
  let I : Coordinates := ⟨.zero,.one,.zero,.zero⟩
  let V := Q.mul A
  let B := coordSum ((V.mul I).mul Q.conj) ((Q.mul I).mul V.conj)
  let H : Coordinates := ⟨.zero,.zero,(Expr.var 6).double,(Expr.var 5).double.neg⟩
  let C := (Q.mul H).mul Q.conj
  let t := vals q a b c
  Quaternion.ext (B.w.sound C.w t rfl) (B.x.sound C.x t rfl)
    (B.y.sound C.y t rfl) (B.z.sound C.z t rfl)

theorem reflected_linear_term (q : Quaternion) (a b c : Int) :
    linearTerm q (q.mul (tangent a b c)) = linearTerm q (q.mul (tangent (-a) b c)) := by
  rw [tangent_linear_term,tangent_linear_term]

theorem reflected_speed (q : Quaternion) (a b c : Int) :
    (q.mul (tangent a b c)).normSq = (q.mul (tangent (-a) b c)).normSq := by
  rw [Quaternion.normSq_mul,Quaternion.normSq_mul]
  apply congrArg q.normSq.mul
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem body_dot (a b c : Int) : (tangent a b c).dot (tangent (-a) b c) =
    (b*b+c*c)-a*a := by
  change (0*0+a*(-a))+(b*b+c*c) = _
  rw [Int.mul_neg]
  omega

theorem projected_speed (q : Quaternion) (a b c : Int) (hq : q.dot q = 1) :
    let v := linearTerm q (q.mul (tangent a b c))
    v.dot v = 4*(b*b+c*c) := by
  dsimp only
  rw [tangent_linear_term,Quaternion.dot_mul_right,Quaternion.dot_mul_left]
  have hc : q.conj.dot q.conj = q.dot q := by
    rw [← Quaternion.normSq_cast,← Quaternion.normSq_cast,Quaternion.normSq_conj]
  rw [hc,hq]
  change 1*(1*((0*0+0*0)+((c+c)*(c+c)+(-(b+b))*(-(b+b))))) = _
  simp only [Int.one_mul,Int.neg_mul_neg,Int.add_mul,Int.mul_add]
  omega

theorem aligned_dot (q : Quaternion) (a b c : Int) (hq : q.dot q = 1) :
    let v := q.mul (tangent a b c)
    let w := q.mul (tangent (-a) b c)
    let z := linearTerm q v
    2*(v.dot w) = z.dot z-2*(v.dot v) := by
  dsimp only
  rw [projected_speed q a b c hq,Quaternion.dot_mul_left,Quaternion.dot_mul_left,hq,body_dot]
  change 2*(1*((b*b+c*c)-a*a)) = 4*(b*b+c*c)-2*(1*((0*0+a*a)+(b*b+c*c)))
  simp only [Int.one_mul]
  omega

theorem orthogonal_iff (q : Quaternion) (a b c : Int) (hq : q.dot q = 1) :
    let v := q.mul (tangent a b c)
    let w := q.mul (tangent (-a) b c)
    let z := linearTerm q v
    v.dot w = 0 ↔ z.dot z = 2*(v.dot v) := by
  have h := aligned_dot q a b c hq
  dsimp only at h ⊢
  omega

end Omega.HopfSpeed
```

</details>
