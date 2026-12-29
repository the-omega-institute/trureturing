/- GID: D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary
   mirror-E: none(waiver:normalized-gauge-boundary-limit)
   anchors: []
   utility: none
   digest: Actual normalized gauge triangles have an additive limit at threshold one; reflected unit-radius limit contradiction. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.NormalizedGaugeBoundary
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle
open Filter Topology

/-- Actual literal triangle at normalized coefficients
C=t+(1-t)*ell, in nonincreasing normalized price order. -/
structure NormalizedLiteralTriangle (t A B C : ℝ) where
  w0 : ℝ
  w1 : ℝ
  w2 : ℝ
  h0 : ℝ
  h1 : ℝ
  h2 : ℝ
  q01 : LiteralPricedPair t (t+(1-t)*A) w0 w1 h0 h1
  q12 : LiteralPricedPair t (t+(1-t)*B) w1 w2 h1 h2
  q02 : LiteralPricedPair t (t+(1-t)*C) w0 w2 h0 h2
  order01 : w1≤w0
  order12 : w2≤w1

private theorem normalized_product {t A B C : ℝ} (ht : 0<t) (ht1 : t<1)
    (q : NormalizedLiteralTriangle t A B C) :
    C=A+B+(1-t)/t*A*B := by
  have he := ordered_route_product ht q.q01 q.q12 q.q02 q.order01 q.order12
  have hd : 0<1-t := sub_pos.mpr ht1
  have hh : (t*(1-t))*(C-(A+B+(1-t)/t*A*B))=0 := by
    calc
      _ = t*(t+(1-t)*C)-(t+(1-t)*A)*(t+(1-t)*B) := by
        field_simp
        ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero ht.ne' hd.ne'))

/-- At threshold one, the normalized literal ordered triangles converge
to exact additive gain identities. Unscaled gain differences may vanish. -/
theorem normalized_literal_triangle_limit
    (t A B C : ℕ → ℝ) (a b c : ℝ)
    (ht : ∀ n, 0<t n) (ht1 : ∀ n, t n<1)
    (q : ∀ n, NormalizedLiteralTriangle (t n) (A n) (B n) (C n))
    (hT : Tendsto t atTop (𝓝 1))
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hC : Tendsto C atTop (𝓝 c)) : c=a+b := by
  have hR : Tendsto (fun n => (1-t n)/t n) atTop (𝓝 ((1-1)/1 : ℝ)) :=
    (tendsto_const_nhds.sub hT).div hT one_ne_zero
  have hsum := (hA.add hB).add ((hR.mul hA).mul hB)
  have hfun : C=(fun n => A n+B n+(1-t n)/t n*A n*B n) := by
    funext n
    exact normalized_product (ht n) (ht1 n) (q n)
  have hlim : Tendsto C atTop (𝓝 (a+b)) := by
    rw [hfun]
    simpa using hsum
  exact tendsto_nhds_unique hC hlim

private theorem additive_reflected_impossible
    (A B X Y p q : ℝ)
    (ha : A^2+B^2=1) (hx : X^2+Y^2=1)
    (hax : 1+A*X+B*Y=p) (hxy : 1+X^2-Y^2=q)
    (hay : 1+A*X-B*Y=p+q) (hab : 1+A^2-B^2=2*p+q)
    (hp : 0<p) (hp1 : p<1) : False := by
  have e1 : 2*p+q=2*A^2 := by nlinarith only [ha,hab]
  have e2 : q=2*X^2 := by nlinarith only [hx,hxy]
  have e3 : 2*p+q-2=2*A*X := by nlinarith only [hax,hay]
  have o1 : 2-2*p-q=2*B^2 := by nlinarith only [ha,hab]
  have o2 : 2-q=2*Y^2 := by nlinarith only [hx,hxy]
  have o3 : -q=2*B*Y := by nlinarith only [hax,hay]
  have E : (2*p+q)*q-(2*p+q-2)^2=0 := by rw [e3,e1,e2]; ring
  have O : (2-2*p-q)*(2-q)-q^2=0 := by
    calc
      _ = (2-2*p-q)*(2-q)-(-q)^2 := by ring
      _ = 0 := by rw [o1,o2,o3]; ring
  have hsum : -4*p*(p-1)=0 := by
    calc
      _ = ((2*p+q)*q-(2*p+q-2)^2)+((2-2*p-q)*(2-q)-q^2) := by ring
      _ = 0 := by rw [E,O]; ring
  have hp' := mul_pos hp (sub_pos.mpr hp1)
  nlinarith only [hsum,hp']

/-- Two actual normalized triangle sequences converging to a reflected
unit-radius planar four-contact cannot have first limiting normalized
gain strictly between zero and one. Reflection, angular separation, and
selection of the convergent sequence belong to the separate written
compactness argument. -/
theorem reflected_normalized_boundary_impossible
    (t U V W Y Z : ℕ → ℝ) (a b x y p q : ℝ)
    (ht : ∀ n, 0<t n) (ht1 : ∀ n, t n<1)
    (q1 : ∀ n, NormalizedLiteralTriangle (t n) (U n) (V n) (Y n))
    (q2 : ∀ n, NormalizedLiteralTriangle (t n) (Y n) (W n) (Z n))
    (hT : Tendsto t atTop (𝓝 1))
    (hU : Tendsto U atTop (𝓝 p)) (hV : Tendsto V atTop (𝓝 q))
    (hW : Tendsto W atTop (𝓝 p))
    (hY : Tendsto Y atTop (𝓝 (1+a*x-b*y)))
    (hZ : Tendsto Z atTop (𝓝 (1+a^2-b^2)))
    (ha : a^2+b^2=1) (hx : x^2+y^2=1)
    (hax : 1+a*x+b*y=p) (hxy : 1+x^2-y^2=q)
    (hp : 0<p) (hp1 : p<1) : False := by
  have hy := normalized_literal_triangle_limit t U V Y p q (1+a*x-b*y)
    ht ht1 q1 hT hU hV hY
  have hz := normalized_literal_triangle_limit t Y W Z (1+a*x-b*y) p (1+a^2-b^2)
    ht ht1 q2 hT hY hW hZ
  exact additive_reflected_impossible a b x y p q ha hx hax hxy hy (by linarith only [hy,hz]) hp hp1

end D5.S3.Quantum.Recovery.Projection.NormalizedGaugeBoundary
