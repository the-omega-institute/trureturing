/- GID: D5/S3/Geometry/AngularReadouts/SlabRookPermanentProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookPermanentProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordinary substitution into the original 18k²+3 frame unit-slab coordinate sum yields the k by k permanent over a rational algebra, including dimension zero. -/
import D5.S3.Geometry.AngularReadouts.SlabRookGeometricReadback
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.SlabRookPermanentProjection
open SlabRookIncidences SlabRookTapeEquiv SlabIncidenceTile SlabRookFrameLabels SlabRookFrameProduct
open SlabRookPathReadback SlabRookGeometricReadback SlabIncidenceReadback
open SparsePinnedRay SparseSlotOrientations PrimitiveGateReduction AxisRaySums RectangularRayQueries
open BlueprintRayAddress IntervalSlotReader FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

theorem permanent {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R) :
    aeval (substitution A) (family.poly k)=A.permanent := by
  classical
  let n := frames k
  let b := UnitSlabRecords.box n
  let point (vs : {vs // Accepted k vs}) := address 0 (tape vs.val)
  let src := Finset.univ.image point
  let ps : Pins n := ∅
  let contribution (p : Ray) := aeval (substitution A)
    (score (AxisFramePolynomial.term n) ps (windows k) 0 p)
  have length (vs : {vs // Accepted k vs}) : (tape vs.val).length=n := by
    rw [tape_length,vs.property.1]; dsimp [n,frames]; ring
  have sub : src⊆Finset.Iic b := by
    intro p hp
    obtain ⟨vs,_,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_Iic.mpr
    change address 0 (tape vs.val)≤UnitSlabRecords.box n
    rw [←length vs]
    exact fits vs.val
  have inj : Function.Injective point := by
    intro vs ws eq
    exact Subtype.ext (point_inj _ _ (vs.property.1.trans ws.property.1.symm) eq)
  have on (vs : {vs // Accepted k vs}) : contribution (point vs)=
      ∏ j, ∏ i, if (row vs.val i j 1).1 then A i j else 1 := by
    have yes : verify ps (windows k) 0 (point vs)=true :=
      (gate_witness ..).mpr ⟨tape vs.val,length vs,rfl,vs.property.2.1,by simp [ps]⟩
    unfold contribution point
    rw [score_address _ _ _ _ _ (length vs) yes,term_weight A vs.val vs.property]
  have off (p : Ray) (hp : p∈Finset.Iic b) (out : p∉src) : contribution p=0 := by
    by_cases yes : verify ps (windows k) 0 p=true
    · obtain ⟨gs,len,rfl,pass,_⟩ := (gate_witness ..).mp yes
      let f (i : Fin n) := gs[i.val]'(by rw [len]; exact i.isLt)
      have recover : List.ofFn f=gs := by
        apply List.ext_getElem (List.length_ofFn.trans len.symm)
        simp [f]
      by_contra nz
      have allowed (i : Fin n) : nativeLabel i (f i)≠.zero := by
        intro zero
        apply nz
        unfold contribution
        rw [score_address _ _ _ _ _ len yes,←recover,AxisFramePolynomial.term_on,map_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [aeval_X]
        change value A (nativeLabel i (f i))=0
        rw [zero]; rfl
      obtain ⟨vs,h,eq⟩ := geometric_readback f (recover ▸ pass) allowed
        (show (address 0 (List.ofFn f)).2.2≤1 by rw [recover]; exact (Finset.mem_Iic.mp hp).2.2)
      apply out
      exact Finset.mem_image.mpr ⟨⟨vs,h⟩,Finset.mem_univ _,congrArg (address 0) (eq.symm.trans recover)⟩
    · simp [contribution,score,yes]
  change aeval (substitution A) (∑ p ∈ Finset.Iic b, score (AxisFramePolynomial.term n) ps (windows k) 0 p)=_
  rw [map_sum]
  change ∑ p ∈ Finset.Iic b, contribution p=_
  rw [←Finset.sum_subset sub off,show src=Finset.univ.image point from rfl,Finset.sum_image inj.injOn]
  simpa only [on] using weighted_tapes A

/-- In the polynomial ring on the k² matrix entries this is an ordinary projection identity. -/
theorem symbolic (k : ℕ) :
    aeval (substitution (fun i j : Fin k => X (R:=ℚ) (i,j))) (family.poly k)=
      Matrix.permanent (fun i j : Fin k => X (R:=ℚ) (i,j)) := permanent _

/-- Replacing input leaves preserves the size of the division-free circuit. -/
theorem size_transfer (k s : ℕ) (c : Statement.Computes (family.poly k) s) :
    Statement.Computes (Statement.perm ℚ k) s := by
  let A := Matrix.of fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ)
  let rho (v : AxisFramePolynomial.Var (frames k)) : (Fin k × Fin k) ⊕ ℚ :=
    match label k v with
    | .zero => .inr 0 | .one => .inr 1 | .entry i j => .inl (i,j)
  have eq : OmegaMatching.leaf ∘ rho=substitution A := by
    funext v
    unfold rho substitution
    cases h : label k v <;> simp [OmegaMatching.leaf,A,h]
  have projected := OmegaMatching.computes_project rho c
  rw [eq,←aeval_eq_bind₁,permanent A] at projected
  exact projected

end D5.S3.Geometry.AngularReadouts.SlabRookPermanentProjection
