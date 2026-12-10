/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowPerturbation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowPerturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every sufficiently small rational perturbation along a bounded-degree polynomial direction is the exact curve of a rational board near one common baseline. Preserve the sign conditions and distinct nodes simultaneously. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBaseline

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowPerturbation
open Polynomial Filter Finset
open scoped Topology
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (weightedMatrix)
open KleinOctantSATArrowLeadingCoefficient (node)
open KleinOctantSATArrowInverse (diagonal leading adjust ratio firstRow scale scale_pos denominator)
open KleinOctantSATArrowBaseline (base weights)
open KleinOctantSATWeightedArrowSamples (omitted)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false
variable {d : ℕ}

noncomputable def line (p : ℚ[X]) (d : ℕ) (e : ℚ) := base d+C e*p
private theorem line_zero (p : ℚ[X]) : line p d 0=base d := by simp [line]
private theorem leading_ct (p : ℚ[X]) : ContinuousAt (fun e => leading (line p d e) d) 0 := by
  simp only [leading,line,coeff_add,coeff_C_mul]
  fun_prop

private theorem eval_ct (p : ℚ[X]) (x : ℚ → ℚ) (hx : ContinuousAt x 0) :
    ContinuousAt (fun e => (line p d e).eval (x e)) 0 := by
  simp only [line,eval_add,eval_mul,eval_C]
  exact ((base d).continuous.continuousAt.comp hx).add (continuousAt_id.mul (p.continuous.continuousAt.comp hx))

theorem along (p : ℚ[X]) (hp : p.natDegree≤d+1) (s : I d) (hs : s≠0) :
    ∀ᶠ e : ℚ in 𝓝 0, ∃ A : Matrix (I d) (I d) ℚ, curve A=line p d e := by
  let q := line p d
  let c (e : ℚ) := adjust (q e) d
  let w (e : ℚ) := diagonal s (c e)
  have q0 : q 0=base d := line_zero _
  have b0 : leading (q 0) d=1 := q0 ▸ KleinOctantSATArrowBaseline.leading_one
  have c0 : c 0=1 := by change adjust (q 0) d=1; rw [q0,KleinOctantSATArrowBaseline.adjust_one s hs]
  have w0 : w 0=weights := by change diagonal s (c 0)=_; rw [c0,KleinOctantSATArrowBaseline.diag_one]
  have bc := leading_ct (d:=d) p
  have cc : ContinuousAt c 0 := by
    apply (eval_ct p (fun _ => -1) continuousAt_const).neg.div (bc.mul continuousAt_const)
    change leading (q 0) d*scale d≠0; rw [b0,one_mul]; exact scale_pos.ne'
  have wc (i : I d) : ContinuousAt (fun e => w e i) 0 := by
    dsimp only [w,diagonal]
    split_ifs <;> first | exact continuousAt_const.mul cc | exact continuousAt_const
  have nc (i : I d) : ContinuousAt (fun e => node (w e) i) 0 := continuousAt_const.sub (wc i)
  have rc (i : I d) : ContinuousAt (fun e => ratio (q e) (w e) i) 0 := by
    apply (eval_ct p _ (nc i)).div
    · unfold omitted
      fun_prop (disch := assumption)
    · change omitted (w 0) (node (w 0) i) i≠0
      rw [w0]; exact denominator _ KleinOctantSATArrowBaseline.weights_injective i
  have eb : ∀ᶠ e in 𝓝 (0:ℚ),0<leading (q e) d :=
    bc.tendsto.eventually_const_lt (by rw [b0]; decide : 0<leading (q 0) d)
  have ec : ∀ᶠ e in 𝓝 (0:ℚ),0<c e := cc.tendsto.eventually_const_lt (by rw [c0]; decide)
  have sep : ∀ᶠ e in 𝓝 (0:ℚ),∀ i j : I d,i≠j → w e i≠w e j := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases h : i=j
    · exact Eventually.of_forall (by simp [h])
    have ne : w 0 i-w 0 j≠0 := by rw [w0]; exact sub_ne_zero.mpr (fun eq => h (KleinOctantSATArrowBaseline.weights_injective eq))
    filter_upwards [((wc i).sub (wc j)).eventually_ne ne] with e he _
    exact sub_ne_zero.mp he
  have signs : ∀ᶠ e in 𝓝 (0:ℚ),∀ i : I d,i≠0 → 0<ratio (q e) (w e) i := by
    apply eventually_all.mpr; intro i
    by_cases hi : i=0
    · exact Eventually.of_forall (by simp [hi])
    have at0 : 0<ratio (q 0) (w 0) i := by rw [q0,w0,KleinOctantSATArrowBaseline.ratio_one hi]; decide
    filter_upwards [(rc i).tendsto.eventually_const_lt at0] with e he _
    exact he
  filter_upwards [eb,ec,sep,signs] with e hb hc hinj hsign
  refine ⟨weightedMatrix (firstRow (q e) (w e)) (w e),KleinOctantSATArrowInverse.inverse _ s hs ?_ hb ?_ ?_ ?_⟩
  · apply natDegree_add_le_of_degree_le (KleinOctantSATTwoClauseRookCurve.degree _)
    exact (natDegree_C_mul_le ..).trans hp
  · intro i; change 0≤diagonal s (c e) i; unfold diagonal
    split_ifs <;> positivity
  · intro i j same; by_contra ne; exact hinj i j ne same
  · exact fun i hi => (hsign i hi).le

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowPerturbation
