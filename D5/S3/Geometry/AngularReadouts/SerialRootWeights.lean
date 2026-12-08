/- GID: D5/S3/Geometry/AngularReadouts/SerialRootWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialRootWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single orbit weight at the reference origin enforces the root and normalizes the reflected and expanded witnesses on a serialized formula board. -/
import D5.S3.Geometry.AngularReadouts.SerialNativeReduction
import D5.S3.Geometry.AngularReadouts.BicliqueRootedPermanent

namespace D5.S3.Geometry.AngularReadouts.SerialRootWeights
open BicliqueRootedPermanent BicliqueRootedSAT BicliqueReferenceWindows UnitBicliqueWindows
open BicliqueSupportWindows BicliqueUnlistedSAT ThreeLiteralWireContraction SerialNativeReduction
open MvPolynomial CanonicalGatePaths StarQuotientWeights UniformEdgePathFibers
set_option autoImplicit false
variable {n m : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

abbrev Leaf (n m : ℕ) := Vertex (n+m+9) (m*6+9)
def root : Leaf n m := left (.inr 0)
def repr (o : Fin 5) : Z := ⟨o.val,by omega⟩
def exponent (F : Formula n m) := doubled (row (instanceLabels F))
def normal (k : ℕ) : ℚ := ((2:ℚ)^(k+1))⁻¹

def weight (F : Formula n m) (w : Fin n → R) (v : Leaf n m) (o : Fin 5) : R :=
  if v=root then (if o=0 then algebraMap ℚ R (normal (exponent F)) else 0)
  else assignment w (v,repr o)

private theorem folded (w : Fin n → R) (v : Leaf n m) (x : Z) :
    assignment w (v,repr (orbit x)) = assignment w (v,x) := by
  have hz : ∀ y : Z, repr (orbit y)=0 ↔ y=0 := by decide
  have ht : ∀ y : Z, (repr (orbit y)=2 ∨ repr (orbit y)=7) ↔ (y=2 ∨ y=7) := by decide
  cases v with
  | inl i =>
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl a =>
      obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective a
      cases u <;> simp [assignment,orbitMark,ht]
    | inr => simp [assignment,hz]
  | inr j =>
    obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
    cases b <;> simp [assignment,orbitMark]

private theorem per (F : Formula n m) (w : Fin n → R) (c : Leaf n m → Z) :
    (∏ v, weight F w v (orbit (c v))) =
    ((if c root=0 then algebraMap ℚ R ((2:ℚ)^exponent F)⁻¹ else 0) * ∏ v, assignment w (v,c v)) := by
  let scale := algebraMap ℚ R ((2:ℚ)^exponent F)⁻¹
  have point (v : Leaf n m) : weight F w v (orbit (c v)) =
      (if v=root then (if c root=0 then scale else 0) else 1) * assignment w (v,c v) := by
    by_cases e : v=root
    · subst v
      have hz : ∀ y : Z, orbit y=0 ↔ y=0 := by decide
      by_cases z : c root=0
      · simp only [weight,hz,z,ite_true]
        simp [root,left,assignment,scale,normal,pow_succ,mul_comm]
      · simp [weight,hz,z]
    · simp [weight,e,folded]
  simp only [point,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,scale]

open scoped Classical in
omit [Algebra ℚ R] in
private theorem pin_sum (F : Formula n m) (W : (Leaf n m → Z) → R) :
    (∑ c : Original (windows (instanceLabels F)), if c.val root=0 then W c.val else 0) =
    ∑ c : Original (rowsFor F), W c.val := by
  classical
  let A := Original (windows (instanceLabels F))
  let e : {c : A // c.val root=0} ≃ Original (rowsFor F) := {
    toFun := fun c => ⟨c.val.val,(StarRootPin.fixed ..).mpr ⟨c.property,c.val.property⟩⟩
    invFun := fun c => ⟨⟨c.val,((StarRootPin.fixed ..).mp c.property).2⟩,((StarRootPin.fixed ..).mp c.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Finset.sum_filter]
  trans ∑ c : {c : A // c.val root=0}, W c.val.val
  · exact Finset.sum_subtype _ (fun _ => by simp) _
  · exact e.sum_comp (fun c => W c.val)

open scoped Classical in
theorem serial (F : Formula n m) (w : Fin n → R) :
    let g := instanceLabels F
    (∑ a : Fin (6*((n+m+9)*(m*6+9)*5)) → IntervalSlotReader.Gate,
      if SlotCompletion.tests (List.ofFn a) (checks (n+m+9) (m*6+9)) then
        ∏ i, slots g (by omega) (by omega) (weight F w) i (FreeSlotPolynomial.name (IntervalSlotReader.slot (a i))) else 0) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  classical
  dsimp only
  rw [weight_sum,← BicliqueRootedPermanent.polynomial]
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X,per]
  have pull (c : Leaf n m → Z) :
      (if c root=0 then algebraMap ℚ R ((2:ℚ)^exponent F)⁻¹ else 0) * (∏ v, assignment w (v,c v)) =
      algebraMap ℚ R ((2:ℚ)^exponent F)⁻¹ * (if c root=0 then ∏ v, assignment w (v,c v) else 0) := by
    split <;> simp
  simp only [pull,← Finset.mul_sum,← mul_assoc]
  have cancel : (2:R)^exponent F * algebraMap ℚ R ((2:ℚ)^exponent F)⁻¹=1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2,← map_pow,← map_mul]; simp
  change (2:R)^exponent F * algebraMap ℚ R _ * _=_
  rw [cancel,one_mul]
  exact pin_sum F (fun c => ∏ v, assignment w (v,c v))

end D5.S3.Geometry.AngularReadouts.SerialRootWeights
