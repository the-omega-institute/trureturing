/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The angular grid with one shared six-length tetrahedral metric is a rational polynomial family. The right tetrahedron gives the exact permanent by an ordinary projection, and positive global rescaling preserves the comparison oracle. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronMetric
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateVNP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection MvPolynomial
open KleinOctantSATPivotCoordinates KleinOctantSATTetrahedronMetric
open scoped Classical
variable {q : ℕ} {K : Type*} [CommRing K]

def kernel (c : ℚ →+* K) (L : Lengths K) (i j : Address) := read c L (native i) (native j)
def remaining (G : Address → Address → K) (i : Address) := ∏ t ∈ Finset.univ.erase i, G t t

def localFactor (c : ℚ →+* K) (G : Address → Address → K) (w : K) (i j : Address) :=
  c KleinOctantSATCoordinateClearing.calibration*(remaining G i*remaining G j)*
    (G i i*G j j+(w-1)*(G i j)^2)

noncomputable def value (c : ℚ →+* K) (L : Lengths K) (w : EdgeId q → K) : K :=
  ∑ h : Active q → Address, ∏ e, localFactor c (kernel c L) (w e)
    (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)

abbrev Inputs (q : ℕ) := EdgeId q ⊕ Fin 6
noncomputable def polynomial (q : ℕ) : MvPolynomial (Inputs q) ℚ :=
  value C (fun k => X (.inr k)) (fun e => X (.inl e))

theorem eval_poly (v : Inputs q → ℚ) : eval v (polynomial q)=
    value (RingHom.id ℚ) (fun k => v (.inr k)) (fun e => v (.inl e)) := by
  simp only [polynomial,value,localFactor,kernel,remaining,KleinOctantSATTetrahedronMetric.read,map_sum,map_prod,map_mul,
    map_add,map_sub,map_pow,map_one,eval_C,eval_X,RingHom.id_apply]

/-- Holds also for singular realizations, as an identity of cleared weights. -/
theorem realized (D : Spokes ℚ) (w : EdgeId q → ℚ) :
    value (RingHom.id ℚ) (squared D) w = KleinOctantSATCoordinateClearing.total
      KleinOctantSATCoordinateClearing.calibration w (fun _ => rays D) (fun _ => rays D) := by
  simp only [value,kernel,polarized,localFactor,remaining,rays,KleinOctantSATCoordinateClearing.total,
    KleinOctantSATCoordinateClearing.entry,KleinOctantSATCoordinateClearing.otherMass,RingHom.id_apply]

def referenceMetric : Lengths ℚ := ![1,1,1,2,2,2]

theorem reference_value (w : EdgeId q → ℚ) :
    value (RingHom.id ℚ) referenceMetric w=KleinOctantSATRawPortPrecision.evaluate (fun e => coupling (w e)) := by
  rw [show referenceMetric=squared reference from reference_lengths.symm,realized,reference_rays]
  simp only [KleinOctantSATCoordinateClearing.total,KleinOctantSATCoordinateClearing.native_entry,
    KleinOctantSATRawPortPrecision.evaluate]

def leaves (q : ℕ) : Inputs q → Cell q ⊕ ℚ := Sum.elim (fun e => (label e).swap) (fun k => .inr (referenceMetric k))

noncomputable def family : Statement.Family ℚ where
  vars := Inputs
  fin q := inferInstanceAs (Fintype (Inputs q))
  poly := polynomial

theorem project (q : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ leaves q) (family.poly q)=Statement.perm ℚ q := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k:ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [←aeval_eq_bind₁]
  change (eval v) (eval₂ C _ (polynomial q))=_
  rw [eval_eval₂,show (eval v).comp C=RingHom.id ℚ by ext t; simp,eval₂_id,eval_poly]
  have coeff (e : EdgeId q) : eval v (OmegaMatching.leaf (leaves q (.inl e)))=
      KleinOctantSATCouplingPrecision.parameter v e := by
    unfold leaves KleinOctantSATCouplingPrecision.parameter
    simp only [Sum.elim_inl]
    cases label e <;> simp [OmegaMatching.leaf]
  change value _ (fun k => eval v (C (referenceMetric k))) (fun e => eval v (OmegaMatching.leaf (leaves q (.inl e))))=_
  simp only [eval_C,coeff,reference_value]
  change KleinOctantSATRawPortPrecision.evaluate (KleinOctantSATRawPortPrecision.ideal v)=_
  rw [KleinOctantSATRawPortPrecision.exact v]
  simpa only [Statement.perm,Matrix.permanent,Matrix.of_apply,map_sum,map_prod,eval_X] using
    GridEdgePermanent.partition_eq_permanent (Matrix.of fun i j : Fin q => v (i,j))

theorem size_transfer {q s : ℕ} (h : Statement.Computes (family.poly q) s) :
    Statement.Computes (Statement.perm ℚ q) s := by
  simpa only [project] using OmegaMatching.computes_project (leaves q) h

private theorem kernel_scale (c : ℚ →+* K) (L : Lengths K) (a : K) (i j : Address) :
    kernel c (fun k => a*L k) i j = a*kernel c L i j := by
  simp only [kernel,KleinOctantSATTetrahedronMetric.read,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem remaining_scale (G : Address → Address → K) (a : K) (i : Address) :
    remaining (fun x y => a*G x y) i=a^63*remaining G i := by
  have sz : (Finset.univ.erase i).card=63 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; rfl
  simp only [remaining,Finset.prod_mul_distrib,Finset.prod_const,sz]

theorem homogeneity (c : ℚ →+* K) (L : Lengths K) (w : EdgeId q → K) (a : K) :
    value c (fun k => a*L k) w=a^(128*Fintype.card (EdgeId q))*value c L w := by
  have localScale (e : EdgeId q) (i j : Address) :
      localFactor c (kernel c (fun k => a*L k)) (w e) i j=
      a^128*localFactor c (kernel c L) (w e) i j := by
    have same : kernel c (fun k => a*L k)=fun i j => a*kernel c L i j := funext fun i => funext (kernel_scale c L a i)
    rw [same]
    simp only [localFactor,remaining_scale]
    ring
  simp only [value,localScale,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_mul,Finset.mul_sum]

open KleinOctantSATDyadicSign KleinOctantSATSignCounting KleinOctantSATRootOracle KleinOctantSATRawPortPrecision

theorem count_similar (a : Query q → ℚ → ℚ) (positive : ∀ x s, 0<a x s) (w : Query q → ℚ → EdgeId q → ℚ)
    (err : ∀ (p : Probe q) e, |w p.input (dyadic p) e-KleinOctantSATCouplingPrecision.parameter (data p.input (dyadic p)) e|≤radius q)
    (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => value (RingHom.id ℚ) (fun k => a x s*referenceMetric k) (w x s))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  have same : measured (fun x s => value (RingHom.id ℚ) (fun k => a x s*referenceMetric k) (w x s))=
      measured (fun x s => evaluate (fun e => coupling (w x s e))) := by
    funext p
    dsimp only [measured]
    apply decide_eq_decide.mpr
    have eq := homogeneity (RingHom.id ℚ) referenceMetric (w p.input (dyadic p)) (a p.input (dyadic p))
    rw [reference_value] at eq
    rw [eq]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (c:=0) (b:=evaluate (fun e => coupling (w p.input (dyadic p) e)))
      (pow_pos (positive p.input (dyadic p)) (128*Fintype.card (EdgeId q))))
  rw [same]
  exact count_from_ports w err E


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial
