/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An orientation-weighted sum over the verified primitive coordinates in a unit slab projects over the rationals to the permanent. -/
import D5.S3.Geometry.AngularReadouts.UnitSlabRecords

namespace D5.S3.Geometry.AngularReadouts.UnitSlabPolynomial
open UnitSlabRecords BlueprintRayAddress IntervalTape IntervalRecordCount SlotCompletion
open SparsePinnedRay SparseSlotGraphReduction
set_option autoImplicit false

def points (n : ℕ) (ws : List Window) : Finset Ray :=
  (Finset.Iic (box n)).filter fun p => verify (full n pin) (ws.map shift) 1 p=true

theorem points_eq (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    points n ws=(records n ws).image point := by
  ext p
  simp only [points,Finset.mem_filter,Finset.mem_Iic,verify_point n ws fit,Finset.mem_image]
  constructor
  · rintro ⟨_,bs,h,rfl⟩
    exact ⟨bs,h,rfl⟩
  · rintro ⟨bs,h,rfl⟩
    exact ⟨((mem_records ..).mp h).1 ▸ fits bs,bs,h,rfl⟩

/-- Both the accept bit and the weight are read from the integer coordinates. -/
def weighted {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window) (weight : List Bool → R) :=
  ∑ p ∈ points n ws, ((UnitSlabRecords.decode n p).map weight).getD 0

theorem sum_records {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window)
    (fit : ∀ w ∈ ws, Fits n w) (weight : List Bool → R) :
    weighted n ws weight=∑ bs ∈ records n ws, weight bs := by
  classical
  have rd (bs) (h : bs ∈ records n ws) : UnitSlabRecords.decode n (point bs)=some bs :=
    ((mem_records ..).mp h).1 ▸ read_point bs
  unfold weighted
  rw [points_eq n ws fit,Finset.sum_image]
  · exact Finset.sum_congr rfl fun bs h => by simp [rd bs h]
  · intro a ha b hb eq
    exact Option.some.inj ((rd a ha).symm.trans (eq ▸ rd b hb))

theorem unrestricted_count (n : ℕ) : (points n []).card=2^n := by
  classical
  rw [points_eq _ _ (by simp),Finset.card_image_of_injOn]
  · have yes (xs : List Bool) : passes [] xs := by simp [passes]
    simp [records,yes,Finset.card_image_of_injective _ List.ofFn_injective]
  · intro a ha b hb eq
    have la := ((mem_records ..).mp ha).1
    have lb := ((mem_records ..).mp hb).1
    have ra : UnitSlabRecords.decode n (point a)=some a := la ▸ read_point a
    have rb : UnitSlabRecords.decode n (point b)=some b := lb ▸ read_point b
    exact Option.some.inj (ra.symm.trans (eq ▸ rb))

/-- Even position-dependent weights on the unordered slots give the same term
    on every surviving orientation when all positions have this one pin. -/
theorem visible_only {R : Type*} [CommSemiring R] (n : ℕ) (ws : List Window)
    (fit : ∀ w ∈ ws, Fits n w) (weight : List IntervalSlotReader.Slot → R) :
    weighted n ws (fun bs => weight ((bs.map SlotCompletion.hidden).map IntervalSlotReader.slot)) =
      (records n ws).card • weight (List.replicate n (2,5)) := by
  rw [sum_records n ws fit]
  calc
    _ = ∑ _bs ∈ records n ws, weight (List.replicate n (2,5)) := by
      apply Finset.sum_congr rfl
      intro bs h
      rw [visible,((mem_records ..).mp h).1]
    _ = _ := Finset.sum_const _

open IntervalDifferenceCompiler IntervalWeightedSum

noncomputable def family (k : ℕ) : MvPolynomial (IntervalRookPermanent.Coordinate k) ℚ :=
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
  weighted (length es+1) (compile es) fun bs =>
    monomial (fun i => MvPolynomial.X (some i)) (IntervalDifferenceCompiler.decode bs) *
      (if bs[length es]?.getD false then MvPolynomial.X none else 1)

theorem permanent {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (IntervalRookPermanent.projectVariable A) (family k)=A.permanent := by
  have eq : family k=IntervalRookPermanent.family k := by
    let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
    have fit (w) (hw : w ∈ compile es) : Fits (length es+1) w :=
      ⟨(compile_fits es w hw).1,Nat.le_succ_of_le (compile_fits es w hw).2⟩
    apply sum_records _ _ fit
  rw [eq,IntervalRookPermanent.aeval_family]

end D5.S3.Geometry.AngularReadouts.UnitSlabPolynomial
