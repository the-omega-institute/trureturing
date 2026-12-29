/- GID: D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/CollapsingSectorMoments
   mirror-E: none(waiver:literal-sector-moment-aggregation)
   anchors: []
   utility: none
   digest: Exact finite sector and sparse pair budget inequalities from literal ordered routes. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open scoped BigOperators

/-- Finite product-vector law moment on actual labels. -/
def productMoment {I Ω : Type*} [Fintype Ω] (z : Ω → I → ℝ) (i j : I) : ℝ :=
  ∑ o, z o i*z o j

/-- Literal route data linked to the same global finite law, branch data
and prices, rather than merely postulating a moment coefficient. -/
structure LawMomentRoute {I Ω : Type*} [Fintype Ω]
    (t k : ℝ) (n pi : I → ℝ) (z : Ω → I → ℝ) (i j : I) (C : ℝ) where
  h : ℝ
  u : ℝ
  route : LiteralPricedPair t C (pi i/n i) (pi j/n j) h u
  nIeq : route.nI=n i
  nJeq : route.nJ=n j
  keq : route.k=k
  piIeq : route.piI=pi i
  piJeq : route.piJ=pi j
  Leq : route.L=productMoment z i j

private theorem strict_law_moment {I Ω : Type*} [Fintype Ω]
    {t k : ℝ} {n pi : I → ℝ} {z : Ω → I → ℝ} {i j : I} {C : ℝ}
    (q : LawMomentRoute t k n pi z i j C)
    (ht : 0<t) (hC : t<C) (hp : pi j/n j≤pi i/n i) :
    t*productMoment z i j=C*k*n i*pi j := by
  let p := pricedContact_of_literal q.route ht
  have hG := price_gauge_order p ht hp
  rcases p.contact with ⟨he,_⟩|⟨_,hs,_,_⟩|⟨_,_,_,hr⟩
  · exact (ne_of_gt hC he).elim
  · change t*q.route.L=C*(q.route.k*q.route.nI*q.route.nJ)*(pi j/n j) at hs
    rw [q.Leq,q.keq,q.nIeq,q.nJeq] at hs
    have hnj : n j≠0 := by rw [← q.nJeq]; exact q.route.njPos.ne'
    calc
      _ = C*(k*n i*n j)*(pi j/n j) := hs
      _ = C*k*n i*pi j := by field_simp
  · have he : (t^2)*q.h=C^2*q.h := by
      calc
        _ = t*(t*q.h) := by ring
        _ = t*(C*q.u) := by rw [hr]
        _ = C*(t*q.u) := by ring
        _ = _ := by rw [hG]; ring
    have hEq := mul_right_cancel₀ p.hpos.ne' he
    have hP := mul_pos (sub_pos.mpr hC) (add_pos (lt_trans ht hC) ht)
    nlinarith only [hEq,hP]

private theorem one_sector_sum {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    (z : Ω → I → ℝ) (a b : I) (J : Finset I) (pick : Ω → I) (r : ℝ)
    (hr : 0≤r) (hz : ∀ o i, 0≤z o i)
    (hb : ∀ o, 0<z o a*z o b → pick o∈J ∧ z o a+z o b≤r*z o (pick o)) :
    productMoment z a b≤r*(∑ i∈J, productMoment z i b) ∧
    productMoment z a b≤r*(∑ i∈J, productMoment z a i) := by
  classical
  have hsum : ∀ o, z o a*z o b≤r*(∑ i∈J, z o i*z o b) := by
    intro o
    by_cases h : 0<z o a*z o b
    · obtain ⟨hm,hp⟩ := hb o h
      have h1 : z o a≤r*z o (pick o) := by linarith only [hp,hz o b]
      have h2 := mul_le_mul_of_nonneg_right h1 (hz o b)
      have h3 : z o (pick o)*z o b≤∑ i∈J, z o i*z o b :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hz o i) (hz o b)) hm
      calc
        _ ≤ (r*z o (pick o))*z o b := h2
        _ = r*(z o (pick o)*z o b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr
    · have hn := mul_nonneg (hz o a) (hz o b)
      have hh : z o a*z o b=0 := le_antisymm (le_of_not_gt h) hn
      rw [hh]
      exact mul_nonneg hr (Finset.sum_nonneg fun i _ => mul_nonneg (hz o i) (hz o b))
  have hsum' : ∀ o, z o a*z o b≤r*(∑ i∈J, z o a*z o i) := by
    intro o
    by_cases h : 0<z o a*z o b
    · obtain ⟨hm,hp⟩ := hb o h
      have h1 : z o b≤r*z o (pick o) := by linarith only [hp,hz o a]
      have h2 := mul_le_mul_of_nonneg_left h1 (hz o a)
      have h3 : z o a*z o (pick o)≤∑ i∈J, z o a*z o i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hz o a) (hz o i)) hm
      calc
        _ ≤ z o a*(r*z o (pick o)) := h2
        _ = r*(z o a*z o (pick o)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr
    · have hn := mul_nonneg (hz o a) (hz o b)
      have hh : z o a*z o b=0 := le_antisymm (le_of_not_gt h) hn
      rw [hh]
      exact mul_nonneg hr (Finset.sum_nonneg fun i _ => mul_nonneg (hz o a) (hz o i))
  constructor
  · unfold productMoment
    calc
      _ ≤ ∑ o, r*(∑ i∈J, z o i*z o b) := Finset.sum_le_sum fun o _=>hsum o
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]
  · unfold productMoment
    calc
      _ ≤ ∑ o, r*(∑ i∈J, z o a*z o i) := Finset.sum_le_sum fun o _=>hsum' o
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

/-- Genuine sector budget: nonnegative summation over selected atoms
followed by exact active moment cancellation. The geometric projection
argument supplying the per-atom sector bound is separately written. -/
theorem literal_sector_budget {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    (t k r : ℝ) (n pi : I → ℝ) (C : I → I → ℝ) (z : Ω → I → ℝ)
    (a b : I) (J : Finset I) (pick : Ω → I)
    (qa : LawMomentRoute t k n pi z a b (C a b))
    (qib : ∀ i∈J, LawMomentRoute t k n pi z i b (C i b))
    (qai : ∀ i∈J, LawMomentRoute t k n pi z a i (C a i))
    (ht : 0<t) (hk : 0<k) (hna : 0<n a) (hpb : 0<pi b) (hr : 0≤r)
    (hC : t<C a b) (hW : pi b/n b≤pi a/n a)
    (hCi : ∀ i∈J, t<C i b ∧ t<C a i)
    (hWi : ∀ i∈J, pi b/n b≤pi i/n i ∧ pi i/n i≤pi a/n a)
    (hz : ∀ o i, 0≤z o i)
    (hbound : ∀ o, 0<z o a*z o b → pick o∈J ∧ z o a+z o b≤r*z o (pick o)) :
    n a*C a b≤r*(∑ i∈J, n i*C i b) ∧
    pi b*C a b≤r*(∑ i∈J, pi i*C a i) := by
  obtain ⟨hs1,hs2⟩ := one_sector_sum z a b J pick r hr hz hbound
  have hAB := strict_law_moment qa ht hC hW
  have hIB : ∀ i∈J, t*productMoment z i b=C i b*k*n i*pi b :=
    fun i hi=>strict_law_moment (qib i hi) ht (hCi i hi).1 (hWi i hi).1
  have hAI : ∀ i∈J, t*productMoment z a i=C a i*k*n a*pi i :=
    fun i hi=>strict_law_moment (qai i hi) ht (hCi i hi).2 (hWi i hi).2
  constructor
  · have hle := mul_le_mul_of_nonneg_left hs1 ht.le
    have hsum : t*(∑ i∈J, productMoment z i b)=(k*pi b)*(∑ i∈J, n i*C i b) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hIB i hi]
      ring
    have hstep : (k*pi b)*(n a*C a b)≤(k*pi b)*(r*(∑ i∈J,n i*C i b)) := by
      calc
        _ = t*productMoment z a b := by rw [hAB]; ring
        _ ≤ t*(r*(∑ i∈J,productMoment z i b)) := hle
        _ = _ := by rw [← mul_left_comm r t,hsum]; ring
    exact le_of_mul_le_mul_left hstep (mul_pos hk hpb)
  · have hle := mul_le_mul_of_nonneg_left hs2 ht.le
    have hsum : t*(∑ i∈J, productMoment z a i)=(k*n a)*(∑ i∈J, pi i*C a i) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hAI i hi]
      ring
    have hstep : (k*n a)*(pi b*C a b)≤(k*n a)*(r*(∑ i∈J,pi i*C a i)) := by
      calc
        _ = t*productMoment z a b := by rw [hAB]; ring
        _ ≤ t*(r*(∑ i∈J,productMoment z a i)) := hle
        _ = _ := by rw [← mul_left_comm r t,hsum]; ring
    exact le_of_mul_le_mul_left hstep (mul_pos hk hna)

private theorem sparse_pair_sum {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    (z : Ω → I → ℝ) (a b : I) (P : Finset (I×I)) (pickX pickY : Ω → I) (r : ℝ)
    (hr : 0≤r) (hz : ∀ o i, 0≤z o i)
    (hb : ∀ o, 0<z o a*z o b → (pickX o,pickY o)∈P ∧
      z o a+z o b≤r*z o (pickX o) ∧ z o a+z o b≤r*z o (pickY o)) :
    4*productMoment z a b≤r^2*(∑ p∈P, productMoment z p.1 p.2) := by
  classical
  have hsum : ∀ o, 4*(z o a*z o b)≤r^2*(∑ p∈P, z o p.1*z o p.2) := by
    intro o
    by_cases h : 0<z o a*z o b
    · obtain ⟨hm,hx,hy⟩ := hb o h
      have h0 := add_nonneg (hz o a) (hz o b)
      have h1 := mul_le_mul hx hy h0 (mul_nonneg hr (hz o (pickX o)))
      have h2 : z o (pickX o)*z o (pickY o)≤∑ p∈P, z o p.1*z o p.2 :=
        Finset.single_le_sum (fun p _ => mul_nonneg (hz o p.1) (hz o p.2)) hm
      calc
        _ ≤ (z o a+z o b)^2 := by nlinarith only [sq_nonneg (z o a-z o b)]
        _ ≤ (r*z o (pickX o))*(r*z o (pickY o)) := by simpa [pow_two] using h1
        _ = r^2*(z o (pickX o)*z o (pickY o)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    · have hn := mul_nonneg (hz o a) (hz o b)
      have hh : z o a*z o b=0 := le_antisymm (le_of_not_gt h) hn
      rw [hh,mul_zero]
      exact mul_nonneg (sq_nonneg r) (Finset.sum_nonneg fun p _=>mul_nonneg (hz o p.1) (hz o p.2))
  unfold productMoment
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ o, r^2*(∑ p∈P,z o p.1*z o p.2) := Finset.sum_le_sum fun o _=>hsum o
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

/-- The stronger quadratic mixed budget retains only pairs appearing in
the selected atom family. All moment coefficients come from literal
ordered routes against the same finite product-vector law. -/
theorem literal_sparse_pair_budget {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    (t k r : ℝ) (n pi : I → ℝ) (C : I → I → ℝ) (z : Ω → I → ℝ)
    (a b : I) (P : Finset (I×I)) (pickX pickY : Ω → I)
    (qa : LawMomentRoute t k n pi z a b (C a b))
    (qp : ∀ p∈P, LawMomentRoute t k n pi z p.1 p.2 (C p.1 p.2))
    (ht : 0<t) (hk : 0<k) (hr : 0≤r)
    (hC : t<C a b) (hW : pi b/n b≤pi a/n a)
    (hCp : ∀ p∈P, t<C p.1 p.2)
    (hWp : ∀ p∈P, pi p.2/n p.2≤pi p.1/n p.1)
    (hz : ∀ o i, 0≤z o i)
    (hbound : ∀ o, 0<z o a*z o b → (pickX o,pickY o)∈P ∧
      z o a+z o b≤r*z o (pickX o) ∧ z o a+z o b≤r*z o (pickY o)) :
    4*n a*pi b*C a b≤r^2*(∑ p∈P,n p.1*pi p.2*C p.1 p.2) := by
  have hs := sparse_pair_sum z a b P pickX pickY r hr hz hbound
  have hAB := strict_law_moment qa ht hC hW
  have hP : ∀ p∈P, t*productMoment z p.1 p.2=C p.1 p.2*k*n p.1*pi p.2 :=
    fun p hp=>strict_law_moment (qp p hp) ht (hCp p hp) (hWp p hp)
  have hle := mul_le_mul_of_nonneg_left hs ht.le
  have hsum : t*(∑ p∈P,productMoment z p.1 p.2)=k*(∑ p∈P,n p.1*pi p.2*C p.1 p.2) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hP p hp]
    ring
  have hstep : k*(4*n a*pi b*C a b)≤k*(r^2*(∑ p∈P,n p.1*pi p.2*C p.1 p.2)) := by
    calc
      _ = 4*(t*productMoment z a b) := by rw [hAB]; ring
      _ = t*(4*productMoment z a b) := by ring
      _ ≤ t*(r^2*(∑ p∈P,productMoment z p.1 p.2)) := hle
      _ = _ := by rw [← mul_left_comm (r^2) t,hsum]; ring
  exact le_of_mul_le_mul_left hstep hk

end D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments
