/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricEdgeRigidity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricEdgeRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonvanishing diagonal Gram entries, the normalized cleared native edge table is reproduced precisely at weight one or on a similarity metric. Mixed rigid and unit-weight edges preserve the whole partition up to explicit positive gains. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricAngleRigidity

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricEdgeRigidity
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition
open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronPolynomial KleinOctantSATTetrahedronRational
open KleinOctantSATMetricBisectors KleinOctantSATMetricAngleRigidity
open KleinOctantSATCoordinateClearing

def G (L : Lengths ℚ) := kernel (algebraMap ℚ ℚ) L
def gain (L : Lengths ℚ) := calibration*(∏ i, G L i i)^2
def response (w : ℚ) (L : Lengths ℚ) (i j : Address) := 1+(w-1)*KleinOctantSATMetricBisectors.angle L i j
def cleared (w : ℚ) (L : Lengths ℚ) := localFactor (algebraMap ℚ ℚ) (G L) w

private theorem product_at (L : Lengths ℚ) (i : Address) :
    G L i i*remaining (G L) i=∏ k, G L k k := Finset.mul_prod_erase _ (fun k => G L k k) (Finset.mem_univ i)

theorem unit_edge (L : Lengths ℚ) (i j : Address) : cleared 1 L i j=gain L := by
  simp only [cleared,localFactor,sub_self,zero_mul,add_zero,gain]
  rw [pow_two,←product_at L i]
  conv_rhs => rhs; rhs; rw [product_at L i,←product_at L j]
  change calibration*(_*_)*(_*_)=calibration*(_*_)
  ring

theorem normalized (L : Lengths ℚ) (w : ℚ) (i j : Address) (hi : G L i i≠0) (hj : G L j j≠0) :
    cleared w L i j=gain L*response w L i j := by
  unfold gain
  rw [pow_two,←product_at L i]
  conv_rhs => lhs; rhs; rhs; rw [product_at L i,←product_at L j]
  change calibration*(_*_)*(G L i i*G L j j+(w-1)*(G L i j)^2)=
    calibration*(_*_)*(1+(w-1)*((G L i j)^2/(G L i i*G L j j)))
  field_simp

theorem response_iff (L : Lengths ℚ) (w : ℚ) :
    (∀ i j, response w L i j=response w (scale 1) i j) ↔ w=1 ∨ probes L := by
  by_cases h : w=1
  · subst w; simp [response]
  · simp only [h,false_or,←full_kernel L]
    constructor
    · intro eq i j
      have d := add_left_cancel (eq i j)
      exact mul_left_cancel₀ (sub_ne_zero.mpr h) d
    · intro eq i j
      simp only [response,eq]

theorem native_response (w : ℚ) (i j : Address) : response w (scale 1) i j=coupling w i j := by
  have orig := KleinOctantSATPivotCoordinates.native_edge w i j
  have ref : scale (1:ℚ)=squared reference := by rw [reference_lengths]; simp [KleinOctantSATTetrahedronRational.scale]
  have term (i j : Address) : G (scale 1) i j=pair (KleinOctantSATPivotCoordinates.native i) (KleinOctantSATPivotCoordinates.native j) := by
    change KleinOctantSATTetrahedronMetric.read (RingHom.id ℚ) _ _ _=_
    rw [ref,polarized]
    exact congrArg₂ pair (congrFun reference_rays i) (congrFun reference_rays j)
  change 1+(w-1)*((G _ i j)^2/(G _ i i*G _ j j))=_
  rw [term,term,term]
  exact orig

noncomputable def network {q : ℕ} (L : EdgeId q → Lengths ℚ) (w : EdgeId q → ℚ) :=
  KleinOctantSATRawPortPrecision.evaluate fun e => cleared (w e) (L e)

/-- At weight one the factorization even permits singular inputs, with zero gain possible. -/
theorem transfer {q : ℕ} (L : EdgeId q → Lengths ℚ) (w : EdgeId q → ℚ)
    (localOk : ∀ e, w e=1 ∨ (probes (L e) ∧ ∀ i, G (L e) i i≠0)) :
    network L w=(∏ e, gain (L e))*KleinOctantSATRawPortPrecision.evaluate (fun e => coupling (w e)) := by
  have edge (e i j) : cleared (w e) (L e) i j=gain (L e)*coupling (w e) i j := by
    rcases localOk e with eq | ⟨p,nz⟩
    · rw [eq,unit_edge,←native_response]; simp [response]
    · rw [normalized _ _ _ _ (nz i) (nz j),(response_iff _ _).mpr (Or.inr p) i j,native_response]
  simp only [network,KleinOctantSATRawPortPrecision.evaluate,edge,Finset.prod_mul_distrib,Finset.mul_sum]

theorem gain_pos {L : Lengths ℚ} (h : ∀ i, 0<G L i i) : 0<gain L :=
  mul_pos calibration_pos (sq_pos_of_pos (Finset.prod_pos fun i _ => h i))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricEdgeRigidity
