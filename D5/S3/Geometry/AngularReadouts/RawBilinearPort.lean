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
open D5.S3.Geometry.AngularReadouts.ParallelSelectors (tail tailParameter tailParameter_eq)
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

private def baseMatrix : Mat := step 2 * coefficients left right

private theorem base_spec : baseMatrix.det ≠ 0 ∧ base = value baseMatrix := by
  let A := coefficients left right
  obtain ⟨det,eq⟩ := coefficients_spec left right weights_accepted
  have core : transfer left right = value A := by
    ext i j
    rw [eq]
    unfold value form
    ring
  have ha : A.det ≠ 0 := by rw [Matrix.det_fin_two]; exact sub_ne_zero.mpr det
  have hs : (step 2).det ≠ 0 := by decide +kernel
  exact ⟨by rw [baseMatrix,Matrix.det_mul]; exact mul_ne_zero hs ha,
    by rw [base,core,edge_value]; rfl⟩

/-- Explicit inverse over ℚ at the fixed nonsingular base. -/
private def inverse₂ (B : Mat) : Mat :=
  let δ := B 0 0*B 1 1-B 0 1*B 1 0
  !![B 1 1/δ,-B 0 1/δ;-B 1 0/δ,B 0 0/δ]

private theorem cancel_base (B : Mat) (hn : B.det ≠ 0) : inverse₂ B * B = 1 := by
  rw [Matrix.det_fin_two] at hn
  have cancel := mul_inv_cancel₀ hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inverse₂,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv] <;>
    first | linear_combination cancel | ring

/-- The path ends in an eleven-edge two-square core preceded by one edge.
A private two-edge tail on the first terminal absorbs the word's scalar. -/
def physical (ts : List ℚ) (v : ℚ) (i j : Address) : ℚ :=
  tail v i * prepend ts base i j

private def baseInverseRows : Vector (Vector ℚ 2) 2 :=
  Vector.ofFn fun i => Vector.ofFn ((inverse₂ baseMatrix) i)

private def target (A : Mat) : Mat :=
  let product := A * (Matrix.of fun i j : Fin 2 => baseInverseRows[i.val][j.val])
  let rows := Vector.ofFn fun i => Vector.ofFn (product i)
  fun i j => rows[i.val][j.val]

private theorem target_eq (A : Mat) : target A = A * inverse₂ baseMatrix := by
  ext i j
  simp [target,baseInverseRows,Matrix.mul_apply]

/-- The ordered prefix parameters and the final tail parameter are computable rationals. -/
def parameters (A : Mat) : List ℚ × ℚ :=
  let w := EvenAngularWords.compile (target A)
  (w.edges,tailParameter w.multiplier⁻¹)

theorem parameters_spec (A : Mat) :
    Even (parameters A).1.length ∧ (parameters A).1.length ≤ 76 ∧
    ∀ i j, physical (parameters A).1 (parameters A).2 i j = value A i j := by
  let w := EvenAngularWords.compile (target A)
  refine ⟨w.even,w.length_le,?_⟩
  intro i j
  change tail (tailParameter w.multiplier⁻¹) i * prepend w.edges base i j = _
  have cancel : target A * baseMatrix = A := by
    rw [target_eq,mul_assoc,cancel_base baseMatrix base_spec.1,mul_one]
  have mult : word w.edges * baseMatrix = w.multiplier • A := by
    rw [w.evaluates,Matrix.smul_mul,cancel]
  rw [tailParameter_eq,base_spec.2,path_value,mult]
  simp [value,form,Matrix.smul_apply]
  field_simp [w.nonzero]

theorem realize (A : Mat) :
    ∃ (ts : List ℚ) (v : ℚ), Even ts.length ∧ ts.length ≤ 76 ∧ ∀ i j, physical ts v i j = value A i j :=
  ⟨(parameters A).1,(parameters A).2,parameters_spec A⟩

/-- Native conditional sum for the emitted parameters. -/
def port (A : Mat) : Table := physical (parameters A).1 (parameters A).2

theorem port_eq (A : Mat) (i j : Address) : port A i j = value A i j :=
  (parameters_spec A).2.2 i j

/-- An affine factor at a single terminal, with the second terminal free. -/
def line (a b : ℚ) (i : Address) : ℚ :=
  ∑ j : Address, port !![a/64,0;b/64,0] i j

theorem line_eq (a b : ℚ) (i : Address) : line a b i = a+b*angle i := by
  simp [line,port_eq,value,form,Address]
  ring

end D5.S3.Geometry.AngularReadouts.RawBilinearPort
