/- GID: D5/S3/Geometry/AngularReadouts/ExactOneDisjointWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneDisjointWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read variable weights directly from the coordinate. The sum equals the assignment polynomial and has an explicit division-free Boolean witness summand over the rationals. -/
import D5.S3.Geometry.AngularReadouts.ExactOneDisjointCells

namespace D5.S3.Geometry.AngularReadouts.ExactOneDisjointWeights
open ExactOneRookBlocks (Formula Satisfies)
open ExactOneDisjointCells SlabRookMaskedCoordinates SlabRookIncidences SlabRookSelectionLinks
open SlabIncidenceTile SlabRookFrameLabels BlueprintRayAddress MvPolynomial
open scoped Classical
set_option autoImplicit false

def readBit {v : ℕ} (m : ℕ) (p : Ray) (x : Fin v) : Bool :=
  match SparseEdgeSlotColoring.reads (frames (order v m)) p with
  | none => false
  | some gs => decide (PlaneGraphTape.pref gs (markPos (varCell m x)) = bitColor true)

theorem bit_recovery {v m : ℕ} (F : Formula v m) (a : {a // Satisfies F a}) (x : Fin v) :
    readBit m ((reduction F) a).val x = a.val x := by
  let z := (ExactOneFourCellBlocks.satisfyingChoices F a).val
  let σ := convertPerm v m (ExactOneFourCellBlocks.assemble z)
  change readBit m (point σ) x = a.val x
  have len : (tape (symbols σ)).length=frames (order v m) := by
    rw [tape_length,(accepted σ).1,frames]; ring
  have decoded := SparseEdgeSlotColoring.read_address (tape (symbols σ))
  rw [len] at decoded
  unfold readBit point
  simp only [decoded,selectedMark]
  have inj : Function.Injective bitColor := by unfold Function.Injective; decide
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,inj.eq_iff]
  exact read_variable z x

noncomputable local instance satType {v m : ℕ} (F : Formula v m) : Fintype {a // Satisfies F a} := by
  classical exact Fintype.ofFinite _

noncomputable local instance pointType {v m : ℕ} (F : Formula v m) : Fintype {p // Instance F p} :=
  Fintype.ofEquiv _ (reduction F)

noncomputable def coordinateSum {v m : ℕ} (F : Formula v m) {R : Type*} [CommSemiring R] (w : Fin v → R) :=
  ∑ p : {p // Instance F p}, ∏ x, if readBit m p.val x then w x else 1

theorem weighted {v m : ℕ} (F : Formula v m) {R : Type*} [CommSemiring R] (w : Fin v → R) :
    coordinateSum F w = ∑ a : {a // Satisfies F a}, ∏ x, if a.val x then w x else 1 := by
  unfold coordinateSum
  rw [←(reduction F).sum_comp]
  simp only [bit_recovery]

/-- Exactly one of three Boolean inputs is true. Repeated input wires are permitted. -/
def one {R : Type*} [CommRing R] (x y z : R) :=
  x*(1-y)*(1-z) + (1-x)*y*(1-z) + (1-x)*(1-y)*z

def bit {R : Type*} [CommRing R] (b : Bool) : R := if b then 1 else 0

private theorem one_bits {R : Type*} [CommRing R] (f : Fin 3 → Bool) :
    one (bit (R:=R) (f 0)) (bit (f 1)) (bit (f 2)) =
      if ∃! t, f t=true then 1 else 0 := by
  have eq : f = ![f 0,f 1,f 2] := by funext t; fin_cases t <;> rfl
  generalize f 0 = a, f 1 = b, f 2 = c at eq ⊢
  subst f
  cases a <;> cases b <;> cases c <;> simp [one,bit,ExistsUnique,Fin.exists_fin_succ,Fin.forall_fin_succ]

/-- Arithmetic operations in both witness and weight inputs. -/
def summand {v m : ℕ} (F : Formula v m) {R : Type*} [CommRing R] (Y W : Fin v → R) :=
  (∏ c, one (Y (F c 0)) (Y (F c 1)) (Y (F c 2))) *
    ∏ x, (1-Y x + Y x*W x)

private theorem on_bits {v m : ℕ} (F : Formula v m) {R : Type*} [CommRing R]
    (a : Fin v → Bool) (w : Fin v → R) :
    summand F (fun x => bit (a x)) w =
      if Satisfies F a then ∏ x, if a x then w x else 1 else 0 := by
  classical
  have gate (c : Fin m) := one_bits (R:=R) (fun t => a (F c t))
  have weight (x : Fin v) : 1-bit (a x)+bit (a x)*w x = if a x then w x else 1 := by
    cases a x <;> simp [bit]
  by_cases h : Satisfies F a
  · have yes (c : Fin m) := (ite_eq_left (h c) : (if ∃! t, a (F c t)=true then (1:R) else 0)=1)
    simp only [summand,weight,gate,yes,Finset.prod_const_one,one_mul,ite_eq_left h]
  · obtain ⟨c,no⟩ := Classical.not_forall.mp h
    have zero := (gate c).trans (ite_eq_right no)
    simp only [summand,ite_eq_right h]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ c) zero) _

theorem boolean_sum {v m : ℕ} (F : Formula v m) {R : Type*} [CommRing R] (w : Fin v → R) :
    coordinateSum F w = ∑ a : Fin v → Bool, summand F (fun x => bit (a x)) w := by
  classical
  rw [weighted]
  simp only [on_bits]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  simp

theorem symbolic {v m : ℕ} (F : Formula v m) :
    coordinateSum F (fun x => X (R:=ℚ) x) =
      ∑ a : Fin v → Bool, summand F (fun x => bit (a x)) (fun x => X (R:=ℚ) x) := boolean_sum _ _

end D5.S3.Geometry.AngularReadouts.ExactOneDisjointWeights
