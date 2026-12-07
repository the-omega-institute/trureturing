/- GID: D5/S3/Geometry/AngularReadouts/AlternatingCycleTransfer
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AlternatingCycleTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cyclic pair of private matched ports with one incoming row has a two-by-two permanent factor and an explicit rational row transfer. -/
import D5.S3.Geometry.AngularReadouts.BinaryMatchingExtension

namespace D5.S3.Geometry.AngularReadouts.AlternatingCycleTransfer
open BinaryMatchingExtension
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A port whose unoccupied diagonal has weight d. -/
def port (A : Matrix ι ι ℚ) (r : ι) (u d : ℚ) (v : ι → ℚ) : Matrix (Option ι) (Option ι) ℚ
  | none, none => d
  | some i, none => if i = r then u else 0
  | none, some j => v j
  | some i, some j => A i j

/-- Eliminating a nonzero diagonal divides the outgoing row by its weight. -/
theorem permanent_port (A : Matrix ι ι ℚ) (r : ι) (u d : ℚ) (v : ι → ℚ) (hd : d ≠ 0) :
    (port A r u d v).permanent =
      d * (Matrix.of (fun i j => A i j + if i = r then u*(v j/d) else 0)).permanent := by
  let B := extend A r u (fun j => v j/d)
  have rep : port A r u d v = B.updateRow none (d • B none) := by
    ext i j
    cases i <;> cases j <;> simp [port,B,extend,Matrix.updateRow,Function.update,field]
  rw [rep,Matrix.permanent_updateRow_smul,Matrix.updateRow_eq_self,permanent_extend]

/-- The two private ports x,y have unit diagonals, and arcs x→y and y→x
of weights a,b. The only external entry is r→x of weight u. -/
def cycle (A : Matrix ι ι ℚ) (r : ι) (u a b : ℚ) (s t : ι → ℚ) :
    Matrix (Option (Option ι)) (Option (Option ι)) ℚ :=
  extend (extend A r u s) none a (fun j => j.elim b t)

private theorem fold_cycle (A : Matrix ι ι ℚ) (r : ι) (u a b : ℚ) (s t : ι → ℚ) :
    (cycle A r u a b s t).permanent =
      (port A r u (1+a*b) (fun j => s j+a*t j)).permanent := by
  unfold cycle
  rw [permanent_extend]
  have folded : (Matrix.of (fun (i j : Option ι) => extend A r u s i j +
      if i = none then a * j.elim b t else 0)) =
      port A r u (1+a*b) (fun j => s j + a*t j) := by
    ext i j
    cases i <;> cases j <;> simp [extend,port]
  exact congrArg Matrix.permanent folded

/-- The closed component has mass 1+ab. An entering path can leave through
either private row with effective numerator s+a t. -/
theorem permanent_cycle (A : Matrix ι ι ℚ) (r : ι) (u a b : ℚ) (s t : ι → ℚ)
    (hd : 1 + a*b ≠ 0) :
    (cycle A r u a b s t).permanent = (1+a*b) *
      (Matrix.of (fun i j => A i j + if i = r then u*((s j + a*t j)/(1+a*b)) else 0)).permanent := by
  rw [fold_cycle,permanent_port _ _ _ _ _ hd]

theorem row_add (A : Matrix ι ι ℚ) (r : ι) (s t : ι → ℚ) :
    (A.updateRow r (s+t)).permanent = (A.updateRow r s).permanent + (A.updateRow r t).permanent := by
  classical
  simp only [Matrix.permanent,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  let k := p.symm r
  have term (v : ι → ℚ) : (∏ j, A.updateRow r v (p j) j) =
      v k * ∏ j ∈ Finset.univ.erase k, A (p j) j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [show p k = r from p.apply_symm_apply _,Matrix.updateRow_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact congrFun (Matrix.updateRow_ne (fun h => (Finset.mem_erase.mp hj).1 (p.eq_symm_apply.mpr h))) _
  rw [term,term,term,Pi.add_apply,add_mul]

/-- Division-free transfer, valid even when the diagonal weight is zero. -/
theorem port_linear (A : Matrix ι ι ℚ) (r : ι) (u d : ℚ) (v : ι → ℚ) :
    (port A r u d v).permanent = d*A.permanent + u*(A.updateRow r v).permanent := by
  let B := extend A r u v
  let Z := extend A r u 0
  have hrow : port A r u d v = B.updateRow none (B none + (d-1) • Z none) := by
    ext i j
    cases i <;> cases j <;> simp [port,B,Z,extend,Matrix.updateRow,Function.update]
  have base : B.updateRow none (Z none) = Z := by
    ext i j
    cases i <;> cases j <;> simp [B,Z,extend,Matrix.updateRow,Function.update]
  have hz : Z.permanent = A.permanent := by
    rw [show Z = extend A r u 0 from rfl,permanent_extend]
    congr 1
    ext i j
    simp
  have upd : Matrix.of (fun i j => A i j + if i = r then u*v j else 0) =
      A.updateRow r (A r + u • v) := by
    ext i j
    by_cases h : i = r <;> simp [Matrix.updateRow,Function.update,h]
  rw [hrow,row_add,Matrix.updateRow_eq_self,Matrix.permanent_updateRow_smul,base,hz]
  change (extend A r u v).permanent + _ = _
  rw [permanent_extend,upd,row_add,Matrix.updateRow_eq_self,Matrix.permanent_updateRow_smul]
  ring

/-- The two closed matchings contribute 1+ab, and an open passage contributes
s+a t. This identity also specializes at 1+ab=0. -/
theorem cycle_linear (A : Matrix ι ι ℚ) (r : ι) (u a b : ℚ) (s t : ι → ℚ) :
    (cycle A r u a b s t).permanent = (1+a*b)*A.permanent +
      u*(A.updateRow r (fun j => s j+a*t j)).permanent := by
  rw [fold_cycle,port_linear]

end D5.S3.Geometry.AngularReadouts.AlternatingCycleTransfer
