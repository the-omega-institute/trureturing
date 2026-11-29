# Two quarter-turn readings of a transverse probe

For a unit direction with azimuth $\phi$, an affine probe at fixed latitude reads $c+a\cos\phi+b\sin\phi$. The three settings $0,\pi/2,-\pi/2$ return $c+a,c+b,c-b$. Subtracting the zero-azimuth reading in both cases removes the common offset. The two contrast rows are $(-1,1)$ and $(-1,-1)$, with Gram matrix $2I$. Thus a hidden transverse signal with both contrasts of absolute value at most $\varepsilon$ occupies exactly the diamond $|a|+|b|\le\varepsilon$. For example, $(a,b)=(1,1)$ has contrast pair $(0,-2)$. The sensing bound here uses the errors of the observed contrasts. A noise model on the raw readings must carry the shared baseline through the subtraction.

For a Bloch vector at polar angle $\theta$ and raw probe $w$, one application has $c=w_z\cos\theta$, $a=w_x\sin\theta$ and $b=w_y\sin\theta$. At a pole the transverse coefficients vanish regardless of the transverse probe direction. For a normalized Born readout the affine factor $1/2$ scales both coefficients. A further identification with arithmetic times or a spacetime model requires specifying its observation map. The finite algebra here has no zeta hypothesis. [Research scope](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7263830600) · [Strict proof and measurements](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7263908354)

## A strict Omega certificate for the two quarter-turn contrasts

Let $c+a$, $c+b$ and $c-b$ be the scalar readings at the reference azimuth, the positive quarter turn and the negative quarter turn. A single unknown additive offset $c$ is shared by the three readings. Subtracting the reference gives $p=b-a$ and $m=-b-a$, so $-(p+m)=2a$ and $p-m=2b$. Over the strict integers, and over finite signed fractions compared by cross multiplication, all three readings agree if and only if $a=b=0$.

Two probes $(a,b)$ and $(u,v)$ can have different offsets. Their contrast differences still satisfy
$$
(p-p')^2+(m-m')^2=2\big((a-u)^2+(b-v)^2\big).
$$
The two recorded contrasts therefore preserve squared transverse distance up to the exact factor two. A single positive quarter turn can hide a nonzero probe, for example $a=b=1$. The result applies to an observer whose azimuth dependence has the stated offset and transverse components. An application to polar-coordinate motion must supply its observation map and account for any vanishing transverse radius. [Research scope](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7263830600)

The strict Lean 4.35.0 module uses OmegaMath v0.2.1 at source commit `7c27e57f7671c6739b42c5c0b6639f9dd3108f50`. The four general declarations on a commutative-ring operation bundle have empty axiom reports. The equivalence assumes cancellable doubling. The concrete integer and finite-rational specializations discharge this condition and each use `[propext]`. The rational proof uses the exact fraction $1/2$, whose product with the ring's $2$ is equivalent to $1$. The full source compiled and the separate `leanchecker` process exited zero. The source SHA-256 is `78dd7dd72f599afec7a82af065ac19940bd9ee8b2e4dd611bafcc48d63899d0a`. [Strict polynomial checker](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/QuadraticExt/Polynomial.lean) · [Ring and signed-fraction operations](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/QuadraticExt/Ring.lean)

<details><summary>Exact Lean source and replay commands</summary>

Save the source as `QuarterTurnObserver.lean`. With the installed release's strict library directory in `STRICT_LIB`, select Lean 4.35.0 and run the commands from the source directory.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o QuarterTurnObserver.olean QuarterTurnObserver.lean
leanchecker QuarterTurnObserver
cat > Audit.lean <<'LEAN'
module
prelude
import all QuarterTurnObserver
#print axioms Omega.QuarterTurnObserver.reconstruct
#print axioms Omega.QuarterTurnObserver.contrast_gram
#print axioms Omega.QuarterTurnObserver.contrast_distance
#print axioms Omega.QuarterTurnObserver.invisible_iff
#print axioms Omega.QuarterTurnObserver.integer_invisible_iff
#print axioms Omega.QuarterTurnObserver.rational_invisible_iff
LEAN
lean Audit.lean
```

```text
'Omega.QuarterTurnObserver.reconstruct' does not depend on any axioms
'Omega.QuarterTurnObserver.contrast_gram' does not depend on any axioms
'Omega.QuarterTurnObserver.contrast_distance' does not depend on any axioms
'Omega.QuarterTurnObserver.invisible_iff' does not depend on any axioms
'Omega.QuarterTurnObserver.integer_invisible_iff' depends on axioms: [propext]
'Omega.QuarterTurnObserver.rational_invisible_iff' depends on axioms: [propext]
```

```lean
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-! Three azimuth readings of a transverse probe with a common additive offset. -/

noncomputable section
@[expose] public section
namespace Omega.QuarterTurnObserver
open Polynomial

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The positive quarter turn minus the zero-azimuth reading. -/
def plus (c a b : A) := r.sub (r.add c b) (r.add c a)

/-- The negative quarter turn minus the same zero-azimuth reading. -/
def minus (c a b : A) := r.sub (r.sub c b) (r.add c a)

private def P : Expr := .sub (.add e0 e2) (.add e0 e1)
private def M : Expr := .sub (.sub e0 e2) (.add e0 e1)

variable (law : r.Laws)
include law

/-- Adding and subtracting the two observed contrasts recovers the doubled components. -/
theorem reconstruct (c a b : A) :
    And (r.eqv (r.neg (r.add (plus r c a b) (minus r c a b))) (r.mul r.two a))
      (r.eqv (r.sub (plus r c a b) (minus r c a b)) (r.mul r.two b)) :=
  let vs := Variables.cons c (.cons a (.cons b (Variables.nil r)))
  And.intro (prove r law vs (.neg (.add P M)) (.mul .two e1) rfl)
    (prove r law vs (.sub P M) (.mul .two e2) rfl)

/-- The squared energy of the measured differences is exactly twice the transverse energy. -/
theorem contrast_gram (c a b : A) :
    r.eqv (r.add (r.square (plus r c a b)) (r.square (minus r c a b)))
      (r.mul r.two (r.add (r.square a) (r.square b))) :=
  prove r law (.cons c (.cons a (.cons b (Variables.nil r))))
    (.add P.square M.square) (.mul .two (.add e1.square e2.square)) rfl

/-- Over a ring with cancellable doubling, agreement at both turns detects zero transverse probe. -/
theorem invisible_iff
    (cancel : ∀ x, r.eqv (r.mul r.two x) r.zero → r.eqv x r.zero) (c a b : A) :
    Iff (And (r.eqv (r.add c b) (r.add c a)) (r.eqv (r.sub c b) (r.add c a)))
      (And (r.eqv a r.zero) (r.eqv b r.zero)) :=
  let z := r.zero
  let negz := law.trans (law.symm (law.zero_add (r.neg z))) (law.add_neg z)
  let zadd := law.zero_add z
  let zsub := law.add_neg z
  let base := r.add c a
  let solve := reconstruct r law c a b
  Iff.intro (fun h =>
    let hp := law.trans (law.sub_congr h.left (law.refl base)) (law.add_neg base)
    let hm := law.trans (law.sub_congr h.right (law.refl base)) (law.add_neg base)
    And.intro
      (cancel a (law.trans (law.symm solve.left)
        (law.trans (law.neg_congr (law.trans (law.add_congr hp hm) zadd)) negz)))
      (cancel b (law.trans (law.symm solve.right) (law.trans (law.sub_congr hp hm) zsub))))
    (fun h =>
      let ha := law.trans (law.add_congr (law.refl c) h.left) (law.add_zero c)
      let hb := law.trans (law.add_congr (law.refl c) h.right) (law.add_zero c)
      let hc := law.trans (law.sub_congr (law.refl c) h.right)
        (law.trans (law.add_congr (law.refl c) negz) (law.add_zero c))
      And.intro (law.trans hb (law.symm ha)) (law.trans hc (law.symm ha)))

/-- The squared distance between two observed contrast pairs ignores both offsets. -/
theorem contrast_distance (c a b d u v : A) :
    r.eqv (r.add (r.square (r.sub (plus r c a b) (plus r d u v)))
        (r.square (r.sub (minus r c a b) (minus r d u v))))
      (r.mul r.two (r.add (r.square (r.sub a u)) (r.square (r.sub b v)))) :=
  let vs := Variables.cons c (.cons a (.cons b (.cons d (.cons u (.cons v (Variables.nil r))))))
  let p' := Expr.sub (.add e3 e5) (.add e3 e4)
  let m' := Expr.sub (.sub e3 e5) (.add e3 e4)
  prove r law vs (.add (Expr.sub P p').square (Expr.sub M m').square)
    (.mul .two (.add (Expr.sub e1 e4).square (Expr.sub e2 e5).square)) rfl

omit law

/-- Exact agreement of three integer readings after clearing a common positive denominator. -/
theorem integer_invisible_iff (c a b : Int) :
    Iff (And (Eq (c.add b) (c.add a)) (Eq (c.sub b) (c.add a)))
      (And (Eq a Int.zero) (Eq b Int.zero)) :=
  invisible_iff intRing intRingLaws
    (fun _ h => (Int.mul_eq_zero.mp h).elim
      (fun hz => False.elim (Int.ofNat_succ_ne_zero (Nat.succ Nat.zero) hz)) (fun hz => hz))
    c a b

/-- The finite signed fractions use equivalence by cross multiplication at their positive denominators. -/
theorem rational_invisible_iff (c a b : FiniteRatio) :
    Iff (And ((c.add b).Equivalent (c.add a)) ((c.sub b).Equivalent (c.add a)))
      (And (a.Equivalent FiniteRatio.zero) (b.Equivalent FiniteRatio.zero)) :=
  let r := rationalRing
  let law := rationalRingLaws
  let half : FiniteRatio := ⟨Int.one, Nat.succ Nat.zero⟩
  have unit : r.eqv (r.mul half r.two) r.one := rfl
  invisible_iff r law (fun x h =>
    law.trans (law.symm (law.one_mul x))
      (law.trans (law.mul_congr (law.symm unit) (law.refl x))
        (law.trans (law.mul_assoc half r.two x)
          (law.trans (law.mul_congr (law.refl half) h) (law.mul_zero half))))) c a b

end Omega.QuarterTurnObserver
```

</details>
