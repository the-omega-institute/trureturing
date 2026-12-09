/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPivotCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPivotCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The 64 rational depth-three pivot triples realize the exact port coupling. Joint scalar and endpoint errors propagate by a uniform relative-coordinate estimate; every original pivot has Euclidean norm at least one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectionError
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRawPortPrecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPivotCoordinates
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATDirectionError
open D5.S3.Geometry.UnitQuaternions OctantEdgeSumFrame
open scoped InnerProductSpace
abbrev Triple := Fin 3 → ℚ
abbrev Space := EuclideanSpace ℝ (Fin 3)
def coords (p : Vertex) : Triple := ![(p.x:ℚ),p.y,p.z]
def vertex (i : Address) : Vertex := OctantLaunchLabelCollision.pivots[i.val]'(by exact i.isLt)
def native (i : Address) := coords (vertex i)
noncomputable def vec (p : Triple) : Space := WithLp.toLp 2 fun i => (p i : ℝ)
def dot (p r : Triple) : ℚ := ∑ i, p i*r i
def overlap (p r : Triple) : ℚ := (dot p r)^2/(dot p p*dot r r)
def edge (w : ℚ) (p r : Triple) : ℚ := 1+(w-1)*overlap p r

theorem inner_vec (p r : Triple) : inner ℝ (vec p) (vec r)=(dot p r:ℝ) := by
  simp [vec,EuclideanSpace.inner_toLp_toLp,dotProduct,dot,mul_comm]

theorem overlap_eq (p r : Triple) : (overlap p r:ℝ)=cosineSq (vec p) (vec r) := by
  rw [quotient,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_vec,inner_vec,inner_vec]
  simp [overlap]

theorem overlap_unit (p r : Triple) : 0≤overlap p r ∧ overlap p r≤1 := by
  have h := cosine_bounds (vec p) (vec r)
  rw [←overlap_eq] at h
  exact_mod_cast h

private theorem vertex_dot (p r : Vertex) : dot (coords p) (coords r)=p.dot r := by
  simp [dot,coords,Vertex.dot,Fin.sum_univ_three]

theorem native_edge (w : ℚ) (i j : Address) : edge w (native i) (native j)=coupling w i j := by
  simp only [edge,overlap,native,vertex_dot]
  rfl

private theorem all_positive : ∀ i : Address, 0<(vertex i).sqNorm := by decide +kernel

theorem native_norm (i : Address) : 1≤‖vec (native i)‖ := by
  have pos : (1:ℝ)≤((vertex i).sqNorm:ℝ) := by exact_mod_cast all_positive i
  have h := inner_vec (native i) (native i)
  rw [real_inner_self_eq_norm_sq,native,vertex_dot] at h
  change ‖vec (native i)‖^2=((vertex i).sqNorm:ℚ) at h
  push_cast at h
  nlinarith [norm_nonneg (vec (native i))]

theorem edge_error (i j : Address) (p r : Triple) (w v : ℚ) {η : ℚ}
    (hp : ‖vec (native i)-vec p‖≤(η:ℝ)*‖vec (native i)‖)
    (hr : ‖vec (native j)-vec r‖≤(η:ℝ)*‖vec (native j)‖) :
    |edge v p r-coupling w i j|≤|v-w|+|w-1| *(8*η) := by
  have nz (k : Address) : vec (native k)≠0 := norm_ne_zero_iff.mp (by linarith [native_norm k])
  have h := relative_error (nz i) (nz j) hp hr
  rw [←overlap_eq,←overlap_eq] at h
  have slope : |overlap p r-overlap (native i) (native j)|≤8*η := by rw [abs_sub_comm]; exact_mod_cast h
  have unit := overlap_unit p r
  rw [←native_edge]
  have split : edge v p r-edge w (native i) (native j) =
      (v-w)*overlap p r+(w-1)*(overlap p r-overlap (native i) (native j)) := by unfold edge; ring
  rw [split]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg unit.1]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left unit.2 (abs_nonneg (v-w)))
    (mul_le_mul_of_nonneg_left slope (abs_nonneg _))

theorem diagonal (w : ℚ) (i : Address) : coupling w i i=w := by
  have pos : (0:ℚ)<(vertex i).sqNorm := by exact_mod_cast all_positive i
  rw [←native_edge,edge,overlap,native,vertex_dot]
  change 1+(w-1)*(((vertex i).sqNorm:ℚ)^2/(((vertex i).sqNorm:ℚ)*(vertex i).sqNorm))=w
  field_simp [pos.ne']
  ring

theorem sup_error {p r : Triple} {δ : ℚ} (h0 : 0≤δ) (h : ∀ k, |p k-r k|≤δ) :
    ‖vec p-vec r‖≤3*(δ:ℝ) := by
  let x := vec p-vec r
  have coord (k : Fin 3) : |x k|≤(δ:ℝ) := by
    change |(p k:ℝ)-(r k:ℝ)|≤_
    exact_mod_cast h k
  have sq (k : Fin 3) : (x k)^2≤(δ:ℝ)^2 := by
    nlinarith [sq_abs (x k),mul_self_le_mul_self (abs_nonneg _) (coord k)]
  have id : ‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2 := by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,Fin.sum_univ_three,pow_two]
  have nn : (0:ℝ)≤δ := by exact_mod_cast h0
  change ‖x‖≤_
  nlinarith [sq 0,sq 1,sq 2,sq_nonneg (δ:ℝ)]

/-- Arbitrarily small nonzero vectors can rotate by a right angle under an
arbitrarily small absolute coordinate error. -/
theorem small_axis_turn (t : ℚ) (ht : 0<t) :
    ∃ p r : Triple, p≠0 ∧ r≠0 ∧ (∀ k, |p k-r k|≤t) ∧ overlap p p=1 ∧ overlap r p=0 := by
  let p : Triple := ![t,0,0]
  let r : Triple := ![0,t,0]
  refine ⟨p,r,fun h => ht.ne' (congrFun h 0),fun h => ht.ne' (congrFun h 1),?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [p,r,abs_of_pos ht,ht.le]
  · simp [overlap,dot,p,Fin.sum_univ_three,pow_two,mul_ne_zero ht.ne' ht.ne']
  · simp [overlap,dot,p,r,Fin.sum_univ_three]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATPivotCoordinates
