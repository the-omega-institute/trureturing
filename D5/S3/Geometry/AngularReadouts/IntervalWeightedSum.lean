/- GID: D5/S3/Geometry/AngularReadouts/IntervalWeightedSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalWeightedSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighting the physical Boolean register slots and summing over all window records gives the admissible Boolean partition function times the exact power of two. -/
import D5.S3.Geometry.AngularReadouts.IntervalDifferenceCompiler

namespace D5.S3.Geometry.AngularReadouts.IntervalWeightedSum
open IntervalRecordCount IntervalDifferenceCompiler
set_option autoImplicit false

variable {R : Type*} [CommSemiring R] {n : ℕ}

def monomial (w : Fin n → R) (a : Fin n → Bool) : R :=
  ∏ i, if a i then w i else 1

/-- All true-frame weights outside the specified physical slots are one. -/
noncomputable def partition (w : Fin n → R) (es : List (Ban n)) :=
  ∑ xs ∈ records (length es) (compile es), monomial w (decode xs)

theorem weighted (w : Fin n → R) (es : List (Ban n)) :
    partition w es = (2:R)^(n+es.length) *
      ∑ a : {a : Fin n → Bool // Valid a es}, monomial w a.val := by
  classical
  let s := records (length es) (compile es)
  have cardinal (a : Fin n → Bool) :
      (s.filter (fun xs => decode xs=a)).card =
        if Valid a es then 2^(n+es.length) else 0 := by
    obtain ⟨ts,hm,hc⟩ := fiber_count a es
    have eq : s.filter (fun xs => decode xs=a) = ts := by
      ext xs
      rw [Finset.mem_filter,hm,mem_records]
      tauto
    rw [eq,hc]
  have outer := Finset.sum_fiberwise_of_maps_to' (s:=s) (t:=Finset.univ) (g:=@decode n)
    (fun _ _ => Finset.mem_univ _) (monomial w)
  unfold partition
  change (∑ xs ∈ s, monomial w (decode xs)) = _
  rw [← outer]
  simp only [Finset.sum_const,nsmul_eq_mul,cardinal,Nat.cast_ite,Nat.cast_zero,Nat.cast_pow,
    Nat.cast_ofNat,ite_mul,zero_mul]
  rw [← Finset.sum_filter,Finset.mul_sum]
  exact Finset.sum_subtype _ (by simp) _

end D5.S3.Geometry.AngularReadouts.IntervalWeightedSum
