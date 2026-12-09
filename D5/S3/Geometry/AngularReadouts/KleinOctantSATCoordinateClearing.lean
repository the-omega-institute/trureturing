/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateClearing
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateClearing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One common positive multiplier per edge clears every squared-norm denominator at once. Calibration by the fixed native directions preserves the exact permanent specialization. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateClearing
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection
open KleinOctantSATPivotCoordinates KleinOctantSATRawPortPrecision
open scoped Classical
variable {q : ℕ} {K : Type*} [CommRing K]

abbrev Rays (K : Type*) := Address → Fin 3 → K

def pair (p r : Fin 3 → K) : K := ∑ k, p k*r k
def mass (p : Rays K) := ∏ i, pair (p i) (p i)
def otherMass (p : Rays K) (i : Address) := ∏ t ∈ Finset.univ.erase i, pair (p t) (p t)

theorem split_mass (p : Rays K) (i : Address) : pair (p i) (p i)*otherMass p i=mass p :=
  Finset.mul_prod_erase _ (fun t => pair (p t) (p t)) (Finset.mem_univ i)

/-- The coefficient is fixed across all orders and all inputs. -/
def calibration : ℚ := (mass native * mass native)⁻¹

def entry (c w : K) (p r : Rays K) (i j : Address) : K :=
  c * (otherMass p i * otherMass r j) *
    (pair (p i) (p i)*pair (r j) (r j)+(w-1)*(pair (p i) (r j))^2)

theorem norm_pos {p : Triple} (h : vec p≠0) : 0<pair p p := by
  have h' := inner_vec p p
  rw [real_inner_self_eq_norm_sq] at h'
  have pos : 0<(dot p p:ℝ) := h' ▸ sq_pos_of_pos (norm_pos_iff.mpr h)
  exact_mod_cast pos

theorem native_positive (i : Address) : 0<pair (native i) (native i) :=
  norm_pos (norm_ne_zero_iff.mp (by linarith [native_norm i]))

theorem calibration_pos : 0<calibration := by
  have pos : 0 < mass native := Finset.prod_pos fun i _ => native_positive i
  exact inv_pos.mpr (mul_pos pos pos)

theorem entry_value (w : ℚ) (p r : Rays ℚ) (i j : Address)
    (hp : 0<pair (p i) (p i)) (hr : 0<pair (r j) (r j)) :
    entry calibration w p r i j = (calibration*(mass p*mass r))*edge w (p i) (r j) := by
  rw [←split_mass p i,←split_mass r j]
  unfold entry edge overlap
  change _ = _*(1+(w-1)*((pair (p i) (r j))^2/(pair (p i) (p i)*pair (r j) (r j))))
  field_simp [hp.ne',hr.ne']

theorem native_entry (w : ℚ) (i j : Address) :
    entry calibration w native native i j = coupling w i j := by
  rw [entry_value _ _ _ _ _ (native_positive i) (native_positive j),native_edge]
  have pos : 0 < mass native := Finset.prod_pos fun t _ => native_positive t
  rw [calibration,inv_mul_cancel₀ (mul_pos pos pos).ne',one_mul]

def scale (P R : EdgeId q → Rays ℚ) := ∏ e, calibration*(mass (P e)*mass (R e))

theorem scale_pos (P R : EdgeId q → Rays ℚ)
    (hp : ∀ e i, vec (P e i)≠0) (hr : ∀ e i, vec (R e i)≠0) : 0<scale P R :=
  Finset.prod_pos fun e _ => mul_pos calibration_pos (mul_pos
    (Finset.prod_pos fun i _ => norm_pos (hp e i)) (Finset.prod_pos fun i _ => norm_pos (hr e i)))

noncomputable def total (c : K) (W : EdgeId q → K) (P R : EdgeId q → Rays K) : K :=
  ∑ h : Active q → Address, ∏ e, entry c (W e) (P e) (R e)
    (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)

theorem total_value (W : EdgeId q → ℚ) (P R : EdgeId q → Rays ℚ)
    (hp : ∀ e i, vec (P e i)≠0) (hr : ∀ e i, vec (R e i)≠0) :
    total calibration W P R = scale P R * evaluate (fun e i j => edge (W e) (P e i) (R e j)) := by
  unfold total evaluate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [entry_value _ _ _ _ _ (norm_pos (hp _ _)) (norm_pos (hr _ _)),Finset.prod_mul_distrib,scale]

theorem sign_iff (W : EdgeId q → ℚ) (P R : EdgeId q → Rays ℚ)
    (hp : ∀ e i, vec (P e i)≠0) (hr : ∀ e i, vec (R e i)≠0) :
    total calibration W P R<0 ↔ evaluate (fun e i j => edge (W e) (P e i) (R e j))<0 := by
  rw [total_value _ _ _ hp hr]
  exact (show ∀ x : ℚ, scale P R*x<0 ↔ x<0 from fun x => by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b:=x) (c:=0) (scale_pos P R hp hr))) _

/-- Independent scalar and Cartesian coordinate variables at every port. -/
abbrev Physical (q : ℕ) := EdgeId q ⊕ (EdgeId q × Bool × Address × Fin 3)

def coord {S : Type*} (v : Physical q → S) (b : Bool) (e : EdgeId q) (i : Address) (k : Fin 3) := v (.inr (e,b,i,k))

noncomputable def polynomial (q : ℕ) : MvPolynomial (Physical q) ℚ :=
  total (MvPolynomial.C calibration) (fun e => MvPolynomial.X (.inl e))
    (coord MvPolynomial.X false) (coord MvPolynomial.X true)

theorem eval_poly (v : Physical q → ℚ) :
    MvPolynomial.eval v (polynomial q)=total calibration (fun e => v (.inl e)) (coord v false) (coord v true) := by
  simp only [polynomial,total,entry,otherMass,pair,coord,map_sum,map_prod,map_mul,map_sub,map_one,map_pow,map_add,MvPolynomial.eval_X,MvPolynomial.eval_C]

def nativeLabels (X : Cell q → ℚ) : Physical q → ℚ :=
  Sum.elim (KleinOctantSATCouplingPrecision.parameter X) (fun (_,_,i,k) => native i k)

theorem native_permanent (A : Matrix (Fin q) (Fin q) ℚ) :
    MvPolynomial.eval (nativeLabels (fun c => A c.1 c.2)) (polynomial q)=A.permanent := by
  rw [eval_poly]
  change total calibration _ (fun _ => native) (fun _ => native) = _
  simp only [total,native_entry]
  exact (partition_records _).symm.trans (GridEdgePermanent.partition_eq_permanent A)

/-- The substitution uses only matrix variables and rational constants. -/
noncomputable def project : Physical q → MvPolynomial (Cell q) ℚ :=
  Sum.elim GridEdgeProjection.substitution (fun (_,_,i,k) => MvPolynomial.C (native i k))

theorem project_permanent (q : ℕ) :
    MvPolynomial.eval₂Hom MvPolynomial.C project (polynomial q)=
      (Matrix.of (fun i j : Fin q => (MvPolynomial.X (i,j) : MvPolynomial (Cell q) ℚ))).permanent := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k:ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  have inst (a : Physical q) : MvPolynomial.eval v (project a)=nativeLabels v a := by
    rcases a with e|⟨e,b,i,k⟩
    · change MvPolynomial.eval v ((label e).elim MvPolynomial.C MvPolynomial.X)=(label e).elim id v
      cases label e <;> simp
    · simp only [project,nativeLabels,Sum.elim_inr,MvPolynomial.eval_C]
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval_eval₂]
  rw [show (MvPolynomial.eval v).comp MvPolynomial.C=RingHom.id ℚ by ext t; simp,MvPolynomial.eval₂_id]
  simp_rw [inst]
  simpa only [Matrix.permanent,Matrix.of_apply,map_sum,map_prod,MvPolynomial.eval_X] using
    native_permanent (Matrix.of fun i j : Fin q => v (i,j))

open KleinOctantSATRootOracle KleinOctantSATDyadicSign KleinOctantSATSignCounting
open KleinOctantSATCoordinateReadout KleinOctantSATCouplingPrecision

/-- The cleared polynomial can be used directly for each comparison, even
though its input-dependent multiplier need not preserve absolute accuracy. -/
theorem count_from_signs (W : Query q → ℚ → EdgeId q → ℚ)
    (P R : Query q → ℚ → EdgeId q → Rays ℚ)
    (hw : ∀ (p : Probe q) e, |W p.input (dyadic p) e-parameter (data p.input (dyadic p)) e|≤tolerance q)
    (hp : ∀ (p : Probe q) e i, Near i (P p.input (dyadic p) e i) (tolerance q))
    (hr : ∀ (p : Probe q) e i, Near i (R p.input (dyadic p) e i) (tolerance q))
    (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => total calibration (W x s) (P x s) (R x s))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  have same : measured (fun x s => total calibration (W x s) (P x s) (R x s))=
      measured (fun x s => evaluate (fun e i j => edge (W x s e) (P x s e i) (R x s e j))) := by
    funext p
    dsimp only [measured]
    exact decide_eq_decide.mpr (sign_iff _ _ _ (fun e i => observed_nonzero i _ (hp p e i))
      (fun e i => observed_nonzero i _ (hr p e i)))
  rw [same]
  exact count_from_coordinates W P R hw hp hr E


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateClearing
