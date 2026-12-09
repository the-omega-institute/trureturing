/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeEdgeInterpolation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeEdgeInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The signed angular partition is reconstructed exactly by E+1 samples with every active edge weight strictly negative. The extrapolation uses fixed signed binomial integers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricNeutralBridge
import D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeEdgeInterpolation
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition KleinOctantSATRawPortPrecision
open SignedPermanentInterpolation InterpolationBinaryWeights Finset Polynomial
open scoped Classical
variable {q : ℕ}

abbrev countEdges (q : ℕ) := Fintype.card (EdgeId q)
def shift (H t w : ℚ) := w-(t+1)*H
noncomputable def partitionAt (w : EdgeId q → ℚ) := evaluate fun e => coupling (w e)

private noncomputable def factor (H w : ℚ) (i j : Address) : ℚ[X] :=
  C (coupling (w-H) i j) + C ((-H)*(coupling 2 i j-1))*X

private theorem factor_eval (H w t : ℚ) (i j : Address) :
    (factor H w i j).eval t=coupling (shift H t w) i j := by
  simp [factor,shift,coupling]
  ring

noncomputable def curve (w : EdgeId q → ℚ) (H : ℚ) : ℚ[X] :=
  ∑ h : Active q → Address, ∏ e, factor H (w e)
    (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)

theorem curve_eval (w : EdgeId q → ℚ) (H t : ℚ) :
    (curve w H).eval t=partitionAt (fun e => shift H t (w e)) := by
  simp only [curve,partitionAt,KleinOctantSATRawPortPrecision.evaluate,eval_finsetSum,eval_prod,factor_eval]

private theorem factor_degree (H w : ℚ) (i j : Address) : (factor H w i j).natDegree≤1 := by
  unfold factor
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X

private theorem sum_product_degree {I J : Type*} [Fintype I] [Fintype J] (p : I → J → ℚ[X])
    (bound : ∀ i j, (p i j).natDegree≤1) : (∑ i, ∏ j, p i j).natDegree≤Fintype.card J := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun j _ => bound i j)

theorem degree (w : EdgeId q → ℚ) (H : ℚ) : (curve w H).natDegree≤countEdges q :=
  sum_product_degree (fun (h : Active q → Address) (e : EdgeId q) => factor H (w e)
    (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)) (fun _ _ => factor_degree ..)

theorem negative {H u : ℚ} (pos : 0<H) (bound : u<H) {D : ℕ} (j : Fin (D+1)) :
    shift H (node j) u<0 := by
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℚ) j.val) pos.le
  unfold shift node
  linarith

theorem interpolate (w : EdgeId q → ℚ) (H : ℚ) :
    partitionAt w=∑ j : Fin (countEdges q+1), (weight j:ℚ) *
      partitionAt (fun e => shift H (node j) (w e)) := by
  have h := at_neg_one (curve w H) (degree w H)
  simpa only [curve_eval,coefficient_eq,shift,neg_add_cancel,zero_mul,sub_zero] using h

/-- A numerator/positive-denominator representation for every shifted scalar. -/
theorem query_code (u : ℤ) (d H D : ℕ) (hd : 0<d) (j : Fin (D+1)) :
    shift H (node j) (u/d)=((u-((j.val:ℤ)+1)*H*d : ℤ):ℚ)/d := by
  unfold shift node
  push_cast
  field_simp

theorem query_bound (u : ℤ) (d H D B : ℕ) (hu : |u|≤B) (hd : d≤B) (j : Fin (D+1)) :
    |u-((j.val:ℤ)+1)*H*d|≤(B:ℤ)+((D:ℤ)+1)*H*B := by
  have hj : (j.val:ℤ)≤D := by exact_mod_cast (show j.val≤D by omega)
  have bd : (d:ℤ)≤B := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_right (show (j.val:ℤ)+1≤(D:ℤ)+1 by omega) (Nat.cast_nonneg (α:=ℤ) H)
  have h2 := mul_le_mul h1 bd (Nat.cast_nonneg d) (by positivity)
  have tri := abs_add_le u (-(((j.val:ℤ)+1)*H*d))
  rw [abs_neg,abs_of_nonneg (by positivity : 0≤((j.val:ℤ)+1)*H*d)] at tri
  exact tri.trans (add_le_add hu h2)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeEdgeInterpolation
