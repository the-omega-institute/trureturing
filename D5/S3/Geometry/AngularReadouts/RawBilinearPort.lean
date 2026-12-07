/- GID: D5/S3/Geometry/AngularReadouts/RawBilinearPort
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawBilinearPort
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An even rational path, the two-square core and an ordinary scalar tail realize every rational bilinear angular readout on all native endpoints. -/
import D5.S3.Geometry.AngularReadouts.EvenAngularWords
import D5.S3.Geometry.AngularReadouts.ParallelSelectors

namespace D5.S3.Geometry.AngularReadouts.RawBilinearPort
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.EvenAngularWords
open D5.S3.Geometry.AngularReadouts.AffinePortGluing
open D5.S3.Geometry.AngularReadouts.ParallelSelectors (tail tail_scalar)
set_option autoImplicit false

abbrev Table := Matrix Address Address ℚ

def value (A : Mat) : Table := fun i j =>
  form (A 0 0+A 0 1*angle j) (A 1 0+A 1 1*angle j) i

def prepend : List ℚ → Table → Table
  | [], N => N
  | t::ts, N => coupling t * prepend ts N

private theorem edge_value (t : ℚ) (A : Mat) :
    coupling t * value A = value (step t*A) := by
  ext i j
  change raw t (form (A 0 0+A 0 1*angle j) (A 1 0+A 1 1*angle j)) i = _
  rw [congrFun (integrate _ _ _) i]
  change form ((t+2)/3*(64*(A 0 0+A 0 1*angle j)+s*(A 1 0+A 1 1*angle j)))
    ((t-1)/6*(s*(A 0 0+A 0 1*angle j)+h*(A 1 0+A 1 1*angle j))) i = _
  simp [value,form,step,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem path_value (ts : List ℚ) (A : Mat) :
    prepend ts (value A) = value (word ts * A) := by
  induction ts with
  | nil => simp [prepend,word]
  | cons t ts ih =>
    rw [prepend,ih,edge_value]
    simp [word,mul_assoc]

private def base : Table := coupling 2 * transfer left right

private theorem base_spec : ∃ B : Mat, B.det ≠ 0 ∧ base = value B := by
  obtain ⟨a,b,c,d,det,eq⟩ := raw_factor_and_minor.1
  let A : Mat := !![a,b;c,d]
  have core : transfer left right = value A := by
    ext i j
    rw [eq]
    simp [value,form,A]
    ring
  have ha : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using sub_ne_zero.mpr det
  have hs : (step 2).det ≠ 0 := by decide +kernel
  exact ⟨step 2*A,by rw [Matrix.det_mul]; exact mul_ne_zero hs ha,
    by rw [base,core,edge_value]⟩

/-- The path ends in an eleven-edge two-square core preceded by one edge.
A private two-edge tail on the first terminal absorbs the word's scalar. -/
def physical (ts : List ℚ) (v : ℚ) (i j : Address) : ℚ :=
  tail v i * prepend ts base i j

theorem realize (A : Mat) :
    ∃ (ts : List ℚ) (v : ℚ), Even ts.length ∧ ts.length ≤ 76 ∧ ∀ i j, physical ts v i j = value A i j := by
  obtain ⟨B,hb,eb⟩ := base_spec
  obtain ⟨ts,he,sz,k,hk,ew⟩ := attain (A*B⁻¹)
  obtain ⟨v,hv⟩ := tail_scalar k⁻¹
  refine ⟨ts,v,he,sz,?_⟩
  have mult : word ts * B = k • A := by
    rw [ew,Matrix.smul_mul,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),mul_one]
  intro i j
  rw [physical,hv,eb,path_value,mult]
  simp [value,form,Matrix.smul_apply]
  field_simp [hk]

/-- Select the finite raw port for each fixed rational coefficient matrix. -/
noncomputable def port (A : Mat) : Table :=
  physical (realize A).choose (realize A).choose_spec.choose

theorem port_eq (A : Mat) (i j : Address) : port A i j = value A i j :=
  (realize A).choose_spec.choose_spec.2.2 i j

/-- An affine factor at a single terminal, with the second terminal free. -/
noncomputable def line (a b : ℚ) (i : Address) : ℚ :=
  ∑ j : Address, port !![a/64,0;b/64,0] i j

theorem line_eq (a b : ℚ) (i : Address) : line a b i = a+b*angle i := by
  simp [line,port_eq,value,form,Address]
  ring

end D5.S3.Geometry.AngularReadouts.RawBilinearPort
