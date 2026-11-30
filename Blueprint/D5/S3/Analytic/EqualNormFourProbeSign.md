# Four identified probe settings with unlabeled binary outcomes on an equal-norm sphere

Each squared reading stays associated with its known probe setting. The two outcome labels can be exchanged independently at each setting. The real-coordinate module verifies the geometric sufficiency criterion and the four specified rows. Dividing each displayed row by 625 gives the unit Bloch probe and preserves equality of squared readings. The strict integer proof and source verification below apply to the rational realization after clearing denominators. [Public strict replay](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264187942)

## A kernel certificate for recovery up to a global sign from four squared readings

Take arbitrary rational rows $a,b,c,d$ in three coordinates. Suppose the four triple determinants are nonzero and each of the three pair partitions $ij\mid kl$ has $(a_i\times a_j)\cdot(a_k\times a_l)\ne0$. If rational states $x,y$ have equal squared norms and identical squared dot products against all four rows, then $x=y$ or $x=-y$. The strict Lean module proves this implication for arbitrary integer coordinates after clearing denominators. Each row can be cleared separately. Both states use the same positive clearing denominator, preserving equal norms. For a pure two-mode window the projectors exchanged by the unlabeled measurement have opposite unit Bloch vectors. [Observation model and geometric criterion](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264100299) · [Scope](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264154003)

Set $u=x-y$ and $v=x+y$. Equal norm gives $u\cdot v=0$, and factoring the difference of squared readings puts each row in the kernel of either $u$ or $v$. The strict proof exhausts all 16 assignments. A triple in either kernel forces that vector to vanish by the scalar Cramer identity. For the split $ab\mid cd$ put $n=a\times b$ and $m=c\times d$. The polynomial identity
$$
(n\cdot e)(u\cdot f)-(n\cdot f)(u\cdot e)
=(a\cdot u)\,b\cdot(e\times f)-(b\cdot u)\,a\cdot(e\times f)
$$
holds for arbitrary test vectors. If $u\cdot m=0$, its application at $e=m$ gives $(n\cdot m)(u\cdot f)=0$ for every $f$, so $u=0$. If $u\cdot m\ne0$, the same identity for $c,d,v$ at $e=u$ gives $(m\cdot u)(v\cdot f)=0$ by orthogonality, so $v=0$. This uses only exact coordinates and scalar cancellation.

For tilt $(k,z)=(4/5,3/5)$ and phase step $(\cos\delta,\sin\delta)=(3/5,4/5)$, multiplying each row by 625 gives $(500,0,375),(300,400,375),(-140,480,375),(-468,176,375)$. The integer declaration `Omega.FourProbe.tilted_certified` verifies all seven nonzero certificates with an empty axiom report. Its companion declarations `Omega.FourProbe.recover` and `Omega.FourProbe.tilted_recover` use `[propext, Classical.choice, Quot.sound]`. In the repository’s real-coordinate module, `D5.S3.Analytic.EqualNormFourProbeSign.tilted_certified`, `recover` and `tilted_recover` each use those three standard axioms. The checked statements concern exact recovery. The separate analytic margin and the cadence at the first zeta zero appear in the geometric study linked above.

<details><summary>Independent integer module and its per-declaration axiom replay</summary>

Lean 4.35.0 compiled the module against OmegaMath v0.2.1 at `7c27e57f7671c6739b42c5c0b6639f9dd3108f50` and an independent `leanchecker` run exited zero. Save the source as `FourProbe.lean`. Its SHA-256 is `a8d92baef388fb513be3fa8ba5dad3d00d47b8637be385f60de71eab625a0639`.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o FourProbe.olean FourProbe.lean
leanchecker FourProbe
cat > Audit.lean <<'LEAN'
module
prelude
import all FourProbe
#print axioms Omega.FourProbe.recover
#print axioms Omega.FourProbe.tilted_certified
#print axioms Omega.FourProbe.tilted_recover
LEAN
lean Audit.lean
```

```text
'Omega.FourProbe.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.FourProbe.tilted_certified' does not depend on any axioms
'Omega.FourProbe.tilted_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
module
prelude
public import OmegaMath.Data.Int

@[expose] public section
namespace Omega.FourProbe

structure Vec where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot (a b : Vec) := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def zero : Vec := ⟨0,0,0⟩
def neg (a : Vec) : Vec := ⟨-a.x,-a.y,-a.z⟩
def plus (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def minus (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def det (a b c : Vec) := dot (cross a b) c
def guard (a b c d : Vec) := dot (cross a b) (cross c d)

private theorem dot_comm (a b : Vec) : dot a b = dot b a := by unfold dot; grind

private theorem test_zero (u : Vec) (h : ∀ e, dot u e = 0) : u = zero := by
  have x := h ⟨1,0,0⟩
  have y := h ⟨0,1,0⟩
  have z := h ⟨0,0,1⟩
  cases u
  simp [dot, zero] at *
  exact ⟨x, y, z⟩

private theorem cramer (a b c u e : Vec) :
    det a b c * dot u e = dot a u * dot (cross b c) e +
      dot b u * dot (cross c a) e + dot c u * dot (cross a b) e := by
  unfold det dot cross
  grind

private theorem triple (a b c u : Vec) (hn : det a b c ≠ 0)
    (ha : dot a u = 0) (hb : dot b u = 0) (hc : dot c u = 0) : u = zero := by
  apply test_zero
  intro e
  have h := cramer a b c u e
  rw [ha, hb, hc] at h
  exact (Int.mul_eq_zero.mp (by simpa using h)).resolve_left hn

private theorem normal_minor (a b u e f : Vec) :
    dot (cross a b) e * dot u f - dot (cross a b) f * dot u e =
      dot a u * dot b (cross e f) - dot b u * dot a (cross e f) := by
  unfold dot cross
  grind

private theorem parallel (a b u e f : Vec) (ha : dot a u = 0) (hb : dot b u = 0) :
    dot (cross a b) e * dot u f = dot (cross a b) f * dot u e := by
  have h := normal_minor a b u e f
  rw [ha, hb] at h
  omega

private theorem pair_split (a b c d u v : Vec) (hn : guard a b c d ≠ 0)
    (ha : dot a u = 0) (hb : dot b u = 0) (hc : dot c v = 0) (hd : dot d v = 0)
    (ortho : dot u v = 0) : u = zero ∨ v = zero := by
  by_cases hm : dot u (cross c d) = 0
  · left
    apply test_zero
    intro e
    have h := parallel a b u (cross c d) e ha hb
    rw [hm] at h
    exact (Int.mul_eq_zero.mp (by simpa [guard] using h)).resolve_left hn
  · right
    apply test_zero
    intro e
    have h := parallel c d v u e hc hd
    rw [dot_comm (cross c d) u, dot_comm v u, ortho] at h
    exact (Int.mul_eq_zero.mp (by simpa using h)).resolve_left hm

/-- All four triple determinants and all three complementary pair-normal products. -/
def certified (a b c d : Vec) : Prop :=
  det a b c ≠ 0 ∧ det a b d ≠ 0 ∧ det a c d ≠ 0 ∧ det b c d ≠ 0 ∧
  guard a b c d ≠ 0 ∧ guard a c b d ≠ 0 ∧ guard a d b c ≠ 0

private theorem branches (a b c d u v : Vec) (h : certified a b c d) (ho : dot u v = 0)
    (ha : dot a u = 0 ∨ dot a v = 0) (hb : dot b u = 0 ∨ dot b v = 0)
    (hc : dot c u = 0 ∨ dot c v = 0) (hd : dot d u = 0 ∨ dot d v = 0) :
    u = zero ∨ v = zero := by
  obtain ⟨abc,abd,acd,bcd,ab,ac,ad⟩ := h
  have rev : dot v u = 0 := (dot_comm v u).trans ho
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first
    | exact Or.inl (triple a b c u abc ha hb hc)
    | exact Or.inl (triple a b d u abd ha hb hd)
    | exact Or.inl (triple a c d u acd ha hc hd)
    | exact Or.inl (triple b c d u bcd hb hc hd)
    | exact Or.inr (triple a b c v abc ha hb hc)
    | exact Or.inr (triple a b d v abd ha hb hd)
    | exact Or.inr (triple a c d v acd ha hc hd)
    | exact Or.inr (triple b c d v bcd hb hc hd)
    | exact pair_split a b c d u v ab ha hb hc hd ho
    | exact pair_split a c b d u v ac ha hc hb hd ho
    | exact pair_split a d b c u v ad ha hd hb hc ho
    | exact (pair_split a b c d v u ab ha hb hc hd rev).symm
    | exact (pair_split a c b d v u ac ha hc hb hd rev).symm
    | exact (pair_split a d b c v u ad ha hd hb hc rev).symm

def same (a x y : Vec) : Prop := dot a x * dot a x = dot a y * dot a y

private theorem local_sign (a x y : Vec) (h : same a x y) :
    dot a (minus x y) = 0 ∨ dot a (plus x y) = 0 := by
  have product : dot a (minus x y) * dot a (plus x y) =
      dot a x * dot a x - dot a y * dot a y := by unfold dot minus plus; grind
  unfold same at h
  rw [h] at product
  exact Int.mul_eq_zero.mp (by simpa using product)

/-- Equal norms and four squared probe readings recover a vector up to one overall sign. -/
theorem recover (a b c d x y : Vec) (h : certified a b c d) (norm : dot x x = dot y y)
    (ha : same a x y) (hb : same b x y) (hc : same c x y) (hd : same d x y) :
    x = y ∨ x = neg y := by
  have ident : dot (minus x y) (plus x y) = dot x x - dot y y := by
    unfold dot minus plus
    grind
  have ho : dot (minus x y) (plus x y) = 0 := by rw [ident, norm]; simp
  rcases branches a b c d (minus x y) (plus x y) h ho (local_sign a x y ha)
    (local_sign b x y hb) (local_sign c x y hc) (local_sign d x y hd) with pos | minusCase
  · left
    cases x
    cases y
    simp [minus, zero] at pos
    grind
  · right
    cases x
    cases y
    simp [plus, zero, neg] at *
    grind

/-- Integer rows of the rational tilted schedule, all on denominator 625. -/
def rowA : Vec := ⟨500,0,375⟩
def rowB : Vec := ⟨300,400,375⟩
def rowC : Vec := ⟨-140,480,375⟩
def rowD : Vec := ⟨-468,176,375⟩

/-- Seven exact nonzero witnesses for the rational tilted circle. -/
theorem tilted_certified : certified rowA rowB rowC rowD := by
  unfold certified
  decide

/-- This four-reading schedule identifies every pair of equal-norm cleared rational states. -/
theorem tilted_recover (x y : Vec) (norm : dot x x = dot y y)
    (ha : same rowA x y) (hb : same rowB x y) (hc : same rowC x y) (hd : same rowD x y) :
    x = y ∨ x = neg y :=
  recover rowA rowB rowC rowD x y tilted_certified norm ha hb hc hd

end Omega.FourProbe
```

</details>
