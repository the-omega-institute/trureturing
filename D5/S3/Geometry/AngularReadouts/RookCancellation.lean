/- GID: D5/S3/Geometry/AngularReadouts/RookCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RookCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Private signs cancel matchings with missing rows over any commutative ring, leaving the permanent of the matrix. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace D5.S3.Geometry.AngularReadouts.RookCancellation

/-- A partial matching assigns columns to rows without repeating a column. -/
abbrev Partial (n : ℕ) :=
  {f : Fin n → Option (Fin n) // ∀ i k j, f i = some j → f k = some j → i = k}

/-- The rows that are unassigned in a partial matching. -/
abbrev Missing {n} (f : Partial n) := {i : Fin n // f.val i = none}

instance instFintypePartial (n : ℕ) : Fintype (Partial n) := by
  letI : DecidablePred
      (fun f : Fin n → Option (Fin n) ↦ ∀ i k j, f i = some j → f k = some j → i = k) :=
    fun _ ↦ inferInstance
  exact Subtype.fintype _

/-- The product of the matrix entries selected by a partial matching. -/
def weight {n R} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (f : Partial n) :=
  ∏ i, (f.val i).elim 1 (A i)

/-- Each missing row contributes a sign chosen by its Boolean marker. -/
def signed {n R} [CommRing R] (f : Partial n) (b : Missing f → Bool) : R :=
  ∏ i : Missing f, if b i then -1 else 1

private theorem sum_signed {n R} [CommRing R] (f : Partial n) :
    (∑ b : Missing f → Bool, signed (R := R) f b) =
      if ∀ i, f.val i ≠ none then 1 else 0 := by
  classical
  unfold signed
  rw [← Fintype.prod_sum (fun (_ : Missing f) (b : Bool) ↦ if b then (-1 : R) else 1)]
  have hsign : (∑ b : Bool, if b then (-1 : R) else 1) = 0 := by
    simp
  simp only [hsign]
  split_ifs with h
  · have : IsEmpty (Missing f) := ⟨fun i ↦ h i.val i.property⟩
    simp
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, not_not.mp hi⟩ : Missing f)) rfl

-- The permanent indexes its factors by columns, so the row assignment uses the inverse.
private def partialOfPerm {n} (σ : Equiv.Perm (Fin n)) : Partial n :=
  ⟨fun i ↦ some (σ.symm i), fun _ _ _ hi hk ↦
    σ.symm.injective ((Option.some.inj hi).trans (Option.some.inj hk).symm)⟩

private theorem partialOfPerm_injective {n} : Function.Injective (@partialOfPerm n) := by
  intro σ τ h
  have hsymm : σ.symm = τ.symm :=
    Equiv.ext fun i ↦ Option.some.inj (congrFun (congrArg Subtype.val h) i)
  simpa using congrArg Equiv.symm hsymm

private theorem exists_partialOfPerm {n} (f : Partial n) (h : ∀ i, f.val i ≠ none) :
    ∃ σ, partialOfPerm σ = f := by
  have hs (i : Fin n) : (f.val i).isSome := Option.isSome_iff_ne_none.mpr (h i)
  let g (i : Fin n) : Fin n := (f.val i).get (hs i)
  have hg (i : Fin n) : some (g i) = f.val i := Option.some_get (hs i)
  have hg_inj : Function.Injective g := by
    intro i k hik
    exact f.property i k (g k) ((hg i).symm.trans (congrArg some hik)) (hg k).symm
  let e := Equiv.ofBijective g hg_inj.bijective_of_finite
  refine ⟨e.symm, Subtype.ext (funext fun i ↦ ?_)⟩
  simpa [partialOfPerm, e] using hg i

/-- Summing the row signs cancels every partial matching with a missing row and leaves
the permanent. -/
theorem cancellation {n R} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (∑ f : Partial n, weight A f * ∑ b : Missing f → Bool, signed f b) = A.permanent := by
  classical
  simp only [sum_signed, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ ↦ partialOfPerm σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp [partialOfPerm]
  · intro σ _ τ _ h
    exact partialOfPerm_injective h
  · intro f hf
    obtain ⟨σ, hσ⟩ := exists_partialOfPerm f (Finset.mem_filter.mp hf).2
    exact ⟨σ, Finset.mem_univ _, hσ⟩
  · intro σ _
    simpa [weight, partialOfPerm] using
      (Fintype.prod_equiv σ (fun j ↦ A (σ j) j) (fun i ↦ A i (σ.symm i))
        (fun j ↦ by rw [σ.symm_apply_apply]))

end D5.S3.Geometry.AngularReadouts.RookCancellation
