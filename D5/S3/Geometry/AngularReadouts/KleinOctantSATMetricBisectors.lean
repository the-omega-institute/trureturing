/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricBisectors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricBisectors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six comparisons in the native octant frame recover the Gram form on three independent rays up to scale. The normalized squared-angle equations recover the signed cross terms. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricBisectors
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATPivotCoordinates KleinOctantSATTetrahedronMetric
open KleinOctantSATTetrahedronPolynomial
variable {K : Type*} [Field K] [CharZero K]

def endpoint : Fin 3 → Address := ![3,23,43]
def midpoint : Fin 3 → Fin 3 → Address := ![![3,48,58],![48,23,53],![58,53,43]]

theorem endpoint_values : ∀ i k, native (endpoint i) k = if i=k then 10 else 2 := by decide +kernel


/-- Totalized squared cosine, using the same six length coordinates in every entry. -/
def angle (L : Lengths K) (i j : Address) :=
  let G := kernel (algebraMap ℚ K) L
  G i j^2/(G i i*G j j)

def probes (L : Lengths K) := ∀ i j : Fin 3, i≠j → angle L (endpoint i) (midpoint i j)=19/27

def gram (L : Lengths K) (i j : Fin 3) := kernel (algebraMap ℚ K) L (endpoint i) (endpoint j)

private theorem coeff_symm (x y : Triple) (k : Fin 6) : coeff x y k=coeff y x k := by
  fin_cases k <;> simp [coeff] <;> ring

theorem gram_symm (L : Lengths K) (i j : Fin 3) : gram L i j=gram L j i := by
  unfold gram kernel KleinOctantSATTetrahedronMetric.read
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_symm]

private theorem midpoint_cross : ∀ i j k,
    2*coeff (native (endpoint i)) (native (midpoint i j)) k =
    coeff (native (endpoint i)) (native (endpoint i)) k+
    coeff (native (endpoint i)) (native (endpoint j)) k := by decide +kernel

private theorem midpoint_self : ∀ i j k,
    4*coeff (native (midpoint i j)) (native (midpoint i j)) k =
    coeff (native (endpoint i)) (native (endpoint i)) k+
    2*coeff (native (endpoint i)) (native (endpoint j)) k+
    coeff (native (endpoint j)) (native (endpoint j)) k := by decide +kernel

theorem angle_formula (L : Lengths K) (i j : Fin 3) :
    angle L (endpoint i) (midpoint i j) =
      (gram L i i+gram L i j)^2 /
      (gram L i i*(gram L i i+2*gram L i j+gram L j j)) := by
  let G := kernel (algebraMap ℚ K) L
  have cross : 2*G (endpoint i) (midpoint i j)=gram L i i+gram L i j := by
    simp only [G,gram,kernel,KleinOctantSATTetrahedronMetric.read,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have row := congrArg (algebraMap ℚ K) (midpoint_cross i j k)
    simp only [map_mul,map_ofNat,map_add] at row
    linear_combination L k * row
  have self : 4*G (midpoint i j) (midpoint i j)=gram L i i+2*gram L i j+gram L j j := by
    simp only [G,gram,kernel,KleinOctantSATTetrahedronMetric.read,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have row := congrArg (algebraMap ℚ K) (midpoint_self i j k)
    simp only [map_mul,map_ofNat,map_add] at row
    linear_combination L k * row
  change G _ _^2/(gram L i i*G _ _)=_
  rw [←self,←cross]
  let u := G (endpoint i) (midpoint i j)
  let v := G (midpoint i j) (midpoint i j)
  change u^2/(gram L i i*v)=(2*u)^2/(gram L i i*(4*v))
  rw [show (2*u)^2=4*u^2 by ring,show gram L i i*(4*v)=4*(gram L i i*v) by ring]
  exact (mul_div_mul_left _ _ (by norm_num : (4:K)≠0)).symm

private theorem bisect {a b c : K}
    (one : (a+c)^2/(a*(a+2*c+b))=19/27)
    (two : (b+c)^2/(b*(a+2*c+b))=19/27) : a=b ∧ 27*c=11*a ∧ a≠0 := by
  have n1 : a*(a+2*c+b)≠0 := by intro z; rw [z,div_zero] at one; norm_num at one
  have n2 : b*(a+2*c+b)≠0 := by intro z; rw [z,div_zero] at two; norm_num at two
  have c1 := (div_eq_div_iff n1 (by norm_num : (27:K)≠0)).mp one
  have c2 := (div_eq_div_iff n2 (by norm_num : (27:K)≠0)).mp two
  have disc : a*b-c^2≠0 := by
    intro zero
    apply n1
    linear_combination (c1 + 27*zero)/8
  have prod : (a-b)*(a*b-c^2)=0 := by linear_combination (b*c1-a*c2)/27
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right disc)
  subst b
  have nz : a+c≠0 := by intro z; rw [z,zero_pow (by decide),zero_div] at one; norm_num at one
  have h : (a+c)*(27*c-11*a)=0 := by linear_combination c1
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz),left_ne_zero_of_mul n1⟩

theorem probe_gram {L : Lengths K} (h : probes L) (i j : Fin 3) (ne : i≠j) :
    gram L i i=gram L j j ∧ 27*gram L i j=11*gram L i i ∧ gram L i i≠0 := by
  have a := h i j ne
  have b := h j i ne.symm
  rw [angle_formula] at a b
  rw [gram_symm L j i] at b
  apply bisect a
  convert b using 2
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricBisectors
