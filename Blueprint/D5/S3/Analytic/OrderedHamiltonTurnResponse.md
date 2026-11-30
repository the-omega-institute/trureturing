# Ordered scalar readings of Hamilton quaternions

The real-coordinate source uses the Hamilton quaternion operations from Mathlib. Its application in S3/Analytic is the ordered-axes scalar observation on a shared spectral clock. Use the same positive ordinate $\gamma$ for all three pulses. The clock assigns a frame rotation angle $\gamma t$ to duration $t$. About a unit imaginary axis $u$ this gives the unit quaternion $q_u(t)=\cos(\gamma t/2)+u\sin(\gamma t/2)$. A duration $t=\pi/(2\gamma)$ gives a quarter turn.

To implement the cited product order, initialize the frame orientation at $Q=1$, with the current frame vector $x$ represented in the laboratory by $Qx\bar Q$. For an axis $u$ expressed in the moving frame, update $Q\gets Qq_u$. The chronological pulses $v,w,s$ then end at $(q_vq_w)q_s$, and $w,v,s$ end at $(q_wq_v)q_s$. Subtracting their readings in that order gives the overlap difference computed from `rightGap`. [Clock calibration and ordered-axes experiment](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264364666)

The theorem holds for arbitrary real Hamilton inputs. The corresponding native strict OmegaMath integer module is provided below. [Public strict replay](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264430884)

## One reference detects a nonzero scalar triple product, and three recover the commutator

In the native strict Hamilton convention let $a,b,t$ be arbitrary integer quaternions, and write $v,w,s$ for their imaginary vectors. The first scalar readings agree, $\operatorname{Re}(ab)=\operatorname{Re}(ba)$. The additive commutator is the pure quaternion $ab-ba=(0,2v\times w)$. Consequently both continuations have signed difference
$$
\operatorname{Re}((ab)t)-\operatorname{Re}((ba)t)
=\operatorname{Re}(t(ab))-\operatorname{Re}(t(ba))
=-2(v\times w)\cdot s .
$$
The identity in `right_response` gives the criterion for a single reference. It distinguishes the two orders exactly when $(v\times w)\cdot s\ne0$. For example, $a=i$, $b=j$, and $t=4+i+j$ give equal readings from both orders even though $ab=k$ and $ba=-k$. The three references $1+i,1+j,1+k$ recover $ab-ba$ by negating the three reported gaps. They all vanish exactly when $v\times w=0$, or equivalently $ab=ba$. The result includes zero imaginary components; for nonzero real axes the cross-product condition means they lie on one line. [Research question](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264389485) · [Ordered AXIOM-Ω experiment](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264364666)

For rational axes one may take cleared factors $(h,V),(k,W),(\ell,T)$ for $1+V/h,1+W/k,1+T/\ell$ with positive denominators. The integer gap is $-2(V\times W)\cdot T$. Dividing by $hk\ell$ restores the unnormalized rational gap. For unit imaginary axes take the three quarter-turn input factors $(1+v)/\sqrt2$, $(1+w)/\sqrt2$, and $(1+s)/\sqrt2$. In the signed-overlap model $\kappa(1,q)=(1+\operatorname{Re}q)/2$, the three unit-quaternion factors contribute $1/(2\sqrt2)$ and the overlap contributes a further $1/2$. The measured difference is $-(v\times w)\cdot s/(2\sqrt2)$. With $v=i,w=j,s=k$ the difference is $-1/(2\sqrt2)$. For an instrument applying active left rotations about fixed laboratory axes, the update $Q\gets q_uQ$ sends the same two chronological sequences to $q_s(q_wq_v)$ and $q_s(q_vq_w)$. Cyclicity of the scalar part makes that difference $+1/(2\sqrt2)$.

The certificate uses the strict package's actual quaternion multiplication and verified integer polynomial normalizer. Lean 4.35.0 compiled and independently replayed the module against OmegaMath v0.2.1 at `7c27e57f7671c6739b42c5c0b6639f9dd3108f50`. In the independent integer module `Omega.OrderedTurns`, the scalar swap, commutator, two signed response identities and coordinate reconstruction each use only `propext`. The integer theorem `Omega.OrderedTurns.reference_zero_iff` equates simultaneous vanishing of all three coordinate gaps with `normal a b = Quaternion.zero`. The two integer biconditionals each use `propext`, `Classical.choice` and `Quot.sound`. In the repository’s real-coordinate module `D5.S3.Analytic.OrderedHamiltonTurnResponse`, all six public theorems use these three standard axioms. [Quaternion multiplication](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/Quaternion.lean#L51) · [Integer polynomial soundness](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/Quaternion/Polynomial.lean#L247)

<details><summary>Strict source, independent kernel replay and individual axiom reports</summary>

Save the following source as `OrderedTurns.lean`. Its SHA-256 is `b043ac156a820447dedd9945caf90626bb4d7b7e3688b34693fc4f4cb42d515e`.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o OrderedTurns.olean OrderedTurns.lean
leanchecker OrderedTurns
cat > Audit.lean <<'LEAN'
module
prelude
import all OrderedTurns
#print axioms Omega.OrderedTurns.scalar_swap
#print axioms Omega.OrderedTurns.commutator
#print axioms Omega.OrderedTurns.right_response
#print axioms Omega.OrderedTurns.left_response
#print axioms Omega.OrderedTurns.reconstruct
#print axioms Omega.OrderedTurns.reference_zero_iff
#print axioms Omega.OrderedTurns.references_iff_commute
LEAN
lean Audit.lean
```

```text
'Omega.OrderedTurns.scalar_swap' depends on axioms: [propext]
'Omega.OrderedTurns.commutator' depends on axioms: [propext]
'Omega.OrderedTurns.right_response' depends on axioms: [propext]
'Omega.OrderedTurns.left_response' depends on axioms: [propext]
'Omega.OrderedTurns.reconstruct' depends on axioms: [propext]
'Omega.OrderedTurns.reference_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.OrderedTurns.references_iff_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
module
prelude
public import OmegaMath.Algebra.Quaternion

/-! The order of two Hamilton factors measured by a third scalar-part reading. -/
noncomputable section
@[expose] public section
namespace Omega.OrderedTurns
open Quaternion.Polynomial

/-- Imaginary cross product embedded as a pure quaternion. -/
def normal (a b : Quaternion) : Quaternion :=
  ⟨Int.zero,(a.y.mul b.z).sub (a.z.mul b.y),(a.z.mul b.x).sub (a.x.mul b.z),
    (a.x.mul b.y).sub (a.y.mul b.x)⟩

def triple (a b t : Quaternion) : Int :=
  let n := normal a b
  ((n.x.mul t.x).add (n.y.mul t.y)).add (n.z.mul t.z)

def rightGap (a b t : Quaternion) : Int :=
  (((a.mul b).mul t).w).sub (((b.mul a).mul t).w)

def leftGap (a b t : Quaternion) : Int :=
  ((t.mul (a.mul b)).w).sub ((t.mul (b.mul a)).w)

private def insert (a : Quaternion) (v : Values) : Values :=
  .cons a.w (.cons a.x (.cons a.y (.cons a.z v)))

private def A := Coordinates.variables 0
private def B := Coordinates.variables 4
private def T := Coordinates.variables 8

private def crossExpr (a b : Coordinates) : Coordinates :=
  ⟨.zero,(a.y.mul b.z).sub (a.z.mul b.y),(a.z.mul b.x).sub (a.x.mul b.z),
    (a.x.mul b.y).sub (a.y.mul b.x)⟩

private def tripleExpr : Expr :=
  let n := crossExpr A B
  ((n.x.mul T.x).add (n.y.mul T.y)).add (n.z.mul T.z)

/-- The scalar part of a Hamilton product forgets the order of its factors. -/
theorem scalar_swap (a b : Quaternion) : (a.mul b).w = (b.mul a).w :=
  (A.mul B).w.sound (B.mul A).w (insert a (insert b .nil)) rfl

/-- The additive commutator is twice the pure cross product, independently of the scalar parts. -/
theorem commutator (a b : Quaternion) :
    (a.mul b).sub (b.mul a) = Quaternion.scale Int.two (normal a b) :=
  let v := insert a (insert b .nil)
  let ab := A.mul B
  let ba := B.mul A
  let rhs := (crossExpr A B).scale (.add .one .one)
  Quaternion.ext ((ab.w.sub ba.w).sound rhs.w v rfl) ((ab.x.sub ba.x).sound rhs.x v rfl)
    ((ab.y.sub ba.y).sound rhs.y v rfl) ((ab.z.sub ba.z).sound rhs.z v rfl)

/-- A third factor on the right reads minus twice the signed scalar triple product. -/
theorem right_response (a b t : Quaternion) :
    rightGap a b t = Int.neg (Int.two.mul (triple a b t)) :=
  let v := insert a (insert b (insert t .nil))
  let lhs := (((A.mul B).mul T).w).sub (((B.mul A).mul T).w)
  lhs.sound (.neg (.mul (.add .one .one) tripleExpr)) v rfl

/-- Left continuation gives the identical response since each scalar product is cyclic. -/
theorem left_response (a b t : Quaternion) :
    leftGap a b t = Int.neg (Int.two.mul (triple a b t)) :=
  (Eq.map₂ Int.sub (scalar_swap t (a.mul b)) (scalar_swap t (b.mul a))).trans
    (right_response a b t)

def axisI : Quaternion := ⟨1,1,0,0⟩
def axisJ : Quaternion := ⟨1,0,1,0⟩
def axisK : Quaternion := ⟨1,0,0,1⟩

/-- Reconstruct the imaginary commutator by negating the three coordinate-reference gaps. -/
theorem reconstruct (a b : Quaternion) :
    (a.mul b).sub (b.mul a) =
      ⟨0,-rightGap a b axisI,-rightGap a b axisJ,-rightGap a b axisK⟩ :=
  let v := insert a (insert b .nil)
  let ab := A.mul B
  let ba := B.mul A
  let gap := fun t : Coordinates => ((ab.mul t).w).sub ((ba.mul t).w)
  let i : Coordinates := ⟨.one,.one,.zero,.zero⟩
  let j : Coordinates := ⟨.one,.zero,.one,.zero⟩
  let k : Coordinates := ⟨.one,.zero,.zero,.one⟩
  Quaternion.ext ((ab.w.sub ba.w).sound .zero v rfl)
    ((ab.x.sub ba.x).sound (gap i).neg v rfl)
    ((ab.y.sub ba.y).sound (gap j).neg v rfl)
    ((ab.z.sub ba.z).sound (gap k).neg v rfl)

/-- All three coordinate gaps vanish precisely when the imaginary components have zero cross product. -/
theorem reference_zero_iff (a b : Quaternion) :
    (rightGap a b axisI = 0 ∧ rightGap a b axisJ = 0 ∧ rightGap a b axisK = 0) ↔
      normal a b = Quaternion.zero := by
  rw [right_response, right_response, right_response]
  simp [triple, normal, axisI, axisJ, axisK, Quaternion.zero, Int.zero, Int.two]
  grind

private theorem sub_eq_zero (a b : Quaternion) :
    a.sub b = Quaternion.zero ↔ a = b := by
  cases a
  cases b
  simp [Quaternion.sub, Quaternion.add, Quaternion.neg, Quaternion.zero, Int.zero]
  grind

/-- The three reference readings agree in both orders exactly when the Hamilton factors commute. -/
theorem references_iff_commute (a b : Quaternion) :
    (rightGap a b axisI = 0 ∧ rightGap a b axisJ = 0 ∧ rightGap a b axisK = 0) ↔
      a.mul b = b.mul a := by
  rw [← sub_eq_zero, reconstruct]
  simp [Quaternion.zero, Int.zero]

end Omega.OrderedTurns
```

</details>
