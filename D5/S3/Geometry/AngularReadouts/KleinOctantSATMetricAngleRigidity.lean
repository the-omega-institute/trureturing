/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricAngleRigidity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricAngleRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six normalized angle probes characterize exactly the nonzero similarity metrics of the right reference tetrahedron. They are equivalent to preserving the entire labelled 64-ray angular kernel. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricBisectors
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricAngleRigidity
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATPivotCoordinates KleinOctantSATTetrahedronMetric
open KleinOctantSATTetrahedronPolynomial KleinOctantSATTetrahedronRational KleinOctantSATMetricBisectors
open Matrix
variable {K : Type*} [Field K] [CharZero K]

private def entries : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
private def rows : Matrix (Fin 6) (Fin 6) ℚ := fun r =>
  coeff (native (endpoint (entries r).1)) (native (endpoint (entries r).2))

private def inverseRows : Matrix (Fin 6) (Fin 6) ℚ :=
  ![![9/784,1/3136,1/3136,-3/784,-3/784,1/1568],
    ![1/3136,9/784,1/3136,-3/784,1/1568,-3/784],
    ![1/3136,1/3136,9/784,1/1568,-3/784,-3/784],
    ![1/64,1/64,0,-1/32,0,0],
    ![1/64,0,1/64,0,-1/32,0],
    ![0,1/64,1/64,0,0,-1/32]]

private theorem inverse_check : inverseRows * rows=1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem determine {L M : Lengths K} (h : ∀ i j, gram L i j=gram M i j) : L=M := by
  let f := algebraMap ℚ K
  have eq : rows.map f *ᵥ L=rows.map f *ᵥ M := funext fun r => h (entries r).1 (entries r).2
  have inv : inverseRows.map f * rows.map f=1 := by rw [←Matrix.map_mul,inverse_check]; simp [f]
  have prod := congrArg (fun v => inverseRows.map f *ᵥ v) eq
  simpa only [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec] using prod

private theorem reference_rows : ∀ i j, (∑ k, coeff (native (endpoint i)) (native (endpoint j)) k *
    referenceMetric k) = if i=j then 108 else 44 := by decide +kernel

private theorem scale_entry (a : K) (k : Fin 6) : scale a k=algebraMap ℚ K (referenceMetric k)*a := by
  fin_cases k <;> simp [scale,referenceMetric]

theorem scale_gram (a : K) (i j : Fin 3) : gram (scale a) i j=(if i=j then 108 else 44)*a := by
  have row := congrArg (algebraMap ℚ K) (reference_rows i j)
  simp only [map_sum,map_mul] at row
  unfold KleinOctantSATMetricBisectors.gram kernel KleinOctantSATTetrahedronMetric.read
  simp only [scale_entry,←mul_assoc,←Finset.sum_mul,row]
  split <;> simp_all

theorem scale_kernel (a : K) (i j : Address) : kernel (algebraMap ℚ K) (scale a) i j=
    kernel (algebraMap ℚ K) (scale 1) i j*a := by
  simp only [kernel,KleinOctantSATTetrahedronMetric.read,scale_entry,mul_one,←mul_assoc,Finset.sum_mul]

theorem scale_angle (a : K) (nz : a≠0) (i j : Address) :
    angle (scale a) i j=angle (scale (1:K)) i j := by
  unfold KleinOctantSATMetricBisectors.angle
  simp only [scale_kernel a]
  rw [mul_pow,mul_mul_mul_comm]
  rw [←pow_two,mul_div_mul_right _ _ (pow_ne_zero 2 nz)]

theorem scale_probes (a : K) (nz : a≠0) : probes (scale a) := by
  intro i j ne
  rw [angle_formula]
  simp only [scale_gram,ite_true,ite_eq_right ne]
  field_simp
  ring

theorem rigid (L : Lengths K) : probes L ↔ ∃ a : K, a≠0 ∧ L=scale a := by
  constructor
  · intro h
    let s := gram L 0 0
    have nz : s≠0 := (probe_gram h 0 1 (by decide)).2.2
    refine ⟨s/108,div_ne_zero nz (by norm_num),determine fun i j => ?_⟩
    have diag (t : Fin 3) : gram L t t=s := by
      by_cases eq : t=0
      · subst t; rfl
      · exact (probe_gram h t 0 eq).1
    rw [scale_gram]
    by_cases eq : i=j
    · subst j; rw [ite_eq_left rfl,diag]; ring
    · rw [ite_eq_right eq]
      have cross := (probe_gram h i j eq).2.1
      rw [diag] at cross
      linear_combination cross/27
  · rintro ⟨a,nz,rfl⟩
    exact scale_probes _ nz

theorem full_kernel (L : Lengths K) :
    (∀ i j, angle L i j=angle (scale (1:K)) i j) ↔ probes L := by
  constructor
  · intro h i j ne
    rw [h]
    exact scale_probes 1 one_ne_zero i j ne
  · intro h
    obtain ⟨a,nz,rfl⟩ := (rigid L).mp h
    exact scale_angle a nz


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricAngleRigidity
