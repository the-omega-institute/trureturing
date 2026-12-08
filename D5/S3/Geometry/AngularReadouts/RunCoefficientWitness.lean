/- GID: D5/S3/Geometry/AngularReadouts/RunCoefficientWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RunCoefficientWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonnegative integral monomial slot rows over the rationals, a bounded multiplicity gives an exact coefficient count by fixed-width binary tickets and modular exponentiation on gate runs. -/
import D5.S3.Geometry.AngularReadouts.RayWitnessDegree
import Init.Data.Nat.PowMod

namespace D5.S3.Geometry.AngularReadouts.RunCoefficientWitness
open PackedSlotQueries IntervalSlotReader MvPolynomial
set_option autoImplicit false

variable {v : ℕ} {ι : Type*}
abbrev Entry (v : ℕ) := ℕ × (Fin v → ℕ)
abbrev Input (v : ℕ) := List (WeightedRun (Entry v))

def exponent : Input v → Fin v → ℕ
  | [],_ => 0
  | (f,g,n)::xs,j => n*(f (slot g)).2 j+exponent xs j

def multiplicity : Input v → ℕ
  | [] => 1
  | (f,g,n)::xs => (f (slot g)).1^n*multiplicity xs

/-- Fast modular powering limits intermediates even if a later row contributes zero. -/
def modular (modulus : ℕ) : Input v → ℕ
  | [] => 1%modulus
  | (f,g,n)::xs => (Nat.powMod (f (slot g)).1 n modulus * modular modulus xs)%modulus

theorem modular_exact (M : ℕ) (xs : Input v) : modular M xs=multiplicity xs%M := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨f,g,n⟩ := r
    simp [modular,multiplicity,Nat.powMod_def,ih,Nat.mul_mod]

private noncomputable def index (e : Fin v → ℕ) : Fin v →₀ ℕ := Finsupp.equivFunOnFinite.symm e

private noncomputable def asRows (xs : Input v) : RayWitnessDegree.Rows (Fin v) :=
  xs.map fun r => (fun s => monomial (index (r.1 s).2) ((r.1 s).1 : ℚ),r.2)

theorem monomial_exact (xs : Input v) :
    runProduct (asRows xs)=monomial (index (exponent xs)) (multiplicity xs : ℚ) := by
  induction xs with
  | nil =>
    have z : index (exponent ([] : Input v))=0 := by ext; rfl
    rw [z]; simp [asRows,runProduct,multiplicity]
  | cons r xs ih =>
    obtain ⟨f,g,n⟩ := r
    change (monomial (index (f (slot g)).2) ((f (slot g)).1 : ℚ))^n * runProduct (asRows xs)=_
    rw [ih,monomial_pow,monomial_mul_monomial]
    have ex : n • index (f (slot g)).2 + index (exponent xs) =
        index (exponent ((f,g,n)::xs)) := by
      ext j
      simp [index,exponent,nsmul_eq_mul]
    rw [ex]
    simp [multiplicity]

def accept (t : ℕ) (e : Fin v → ℕ) (xs : Input v) (ticket : Fin (2^t)) : Bool :=
  decide (∀ j, exponent xs j=e j) && decide (ticket.val < modular (2^t+1) xs)

private theorem ticket_count (t k : ℕ) (bound : k≤2^t) :
    (Finset.univ.filter (fun j : Fin (2^t) => j.val<k)).card=k := by
  classical
  by_cases eq : k=2^t
  · subst k
    simp [Fin.is_lt]
  · let j : Fin (2^t) := ⟨k,by omega⟩
    have same : Finset.univ.filter (fun a : Fin (2^t) => a.val<k)=Finset.Iio j := by
      ext a; simp [j,Fin.lt_def]
    rw [same,Fin.card_Iio]

theorem local_count (t : ℕ) (e : Fin v → ℕ) (xs : Input v)
    (bound : (∀ j, exponent xs j=e j) → multiplicity xs≤2^t) :
    (runProduct (asRows xs)).coeff (index e) =
      ((Finset.univ.filter (fun j => accept t e xs j=true)).card : ℚ) := by
  rw [monomial_exact,coeff_monomial]
  by_cases eq : ∀ j, exponent xs j=e j
  · have same := congrArg index (funext eq)
    rw [ite_eq_left same]
    simp [accept,eq,modular_exact,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bound eq)),ticket_count _ _ (bound eq)]
  · have ne : index (exponent xs)≠index e := fun h => eq (fun j => DFunLike.congr_fun h j)
    simp [accept,ne,eq]

/-- Each accepting witness consists of its original index and one fixed-width ticket.
    The coefficient is taken after summing all the original rational slot products. -/
theorem coefficient_count (s : Finset ι) (rows : ι → Input v) (t : ℕ) (e : Fin v → ℕ)
    (bound : ∀ i ∈ s, (∀ j, exponent (rows i) j=e j) → multiplicity (rows i)≤2^t) :
    (RayWitnessDegree.witnessSum s (fun i => asRows (rows i))).coeff (index e) =
      ((s.sigma (fun i => Finset.univ.filter (fun z => accept t e (rows i) z=true))).card : ℚ) := by
  rw [RayWitnessDegree.witnessSum,coeff_sum,Finset.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i hi => local_count t e (rows i) (bound i hi))

end D5.S3.Geometry.AngularReadouts.RunCoefficientWitness
