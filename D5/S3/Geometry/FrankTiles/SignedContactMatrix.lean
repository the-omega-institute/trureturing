/- GID: D5/S3/Geometry/FrankTiles/SignedContactMatrix
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/SignedContactMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Folded spectral weights and equality of the signed and folded contact spectral radii. -/

import D5.S3.Geometry.FrankTiles.ContactRadius
import D5.S3.Geometry.FrankTiles.PrefixGeometry
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! Folded spectral weights and equality of the signed and folded contact spectral radii. -/

section

set_option autoImplicit false
open scoped ENNReal Matrix.Norms.Operator
open FrankAbsorption

namespace FrankContact

noncomputable section

/-- The modulus of a complex eigenvector at the spectral radius is a nonnegative
subeigenvector in the direction needed for cylinder estimates. -/
theorem exists_radius_weight {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧
      ∀ i, realRadius A * v i ≤ ∑ j, A i j * v j := by
  let B := Complex.ofRealHom.mapMatrix A
  obtain ⟨z, hz, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  have he : Module.End.HasEigenvalue B.toLin' z :=
    Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
  obtain ⟨u, hu, hne⟩ := he.exists_hasEigenvector
  have hm : B.mulVec u = z • u := Module.End.mem_eigenspace_iff.mp hu
  have hr' : ‖z‖ = realRadius A := by
    simpa [realRadius, B] using congrArg ENNReal.toReal hr
  refine ⟨fun i => ‖u i‖, fun _ => norm_nonneg _, ?_, fun i => ?_⟩
  · by_contra! h
    apply hne
    ext i
    exact norm_eq_zero.mp (le_antisymm (h i) (norm_nonneg _))
  · have hi : (∑ j, (A i j : ℂ) * u j) = z * u i := congrFun hm i
    rw [← hr', ← norm_mul, ← hi]
    calc
      _ ≤ ∑ j, ‖(A i j : ℂ) * u j‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i _)]

def signedWeight (k : ℕ) (v : State k → ℝ) (s : ℤ) : ℝ :=
  ∑ j : State k, if s.natAbs = height j then v j else 0

theorem signedWeight_nonneg (k : ℕ) {v : State k → ℝ} (hv : ∀ j, 0 ≤ v j) (s : ℤ) :
    0 ≤ signedWeight k v s := by
  classical
  exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [hv j, le_refl 0]

theorem signedWeight_displacement (k : ℕ) (v : State k → ℝ) (i : State k) :
    signedWeight k v (displacement i) = v i := by
  classical
  have h (j : State k) : (displacement i).natAbs = height j ↔ j = i := by
    simp only [displacement, Int.natAbs_natCast, height]
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
  simp [signedWeight, h]

theorem signedWeight_pos_mem_core (k : ℕ) {v : State k → ℝ} {s : ℤ}
    (hs : 0 < signedWeight k v s) : s ∈ contactCoreStates k := by
  classical
  obtain ⟨j, he⟩ : ∃ j : State k, s.natAbs = height j := by
    by_contra! hn
    simp [signedWeight, hn] at hs
  have hsize : (size k : ℤ) = modulus k / 2 := by
    apply Int.toNat_of_nonneg
    unfold modulus
    omega
  have hjl := j.isLt
  rw [contactCoreStates, mem_signedStates]
  unfold height at he
  omega

private theorem signedWeight_neg (k : ℕ) (v : State k → ℝ) (s : ℤ) :
    signedWeight k v (-s) = signedWeight k v s := by simp [signedWeight]

private theorem signedWeight_row (k : ℕ) (v : State k → ℝ) (i : State k) :
    (∑ p : Digit × Digit, signedWeight k v (forwardDisplacement k (displacement i) p.2 p.1)) =
      ∑ j : State k, (contact k i j : ℝ) * v j := by
  classical
  unfold signedWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [contact_apply_forward, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simpa using hp
  · intro a _ b _ h
    simpa using congrArg Prod.swap h
  · intro b hb
    exact ⟨b.swap, by simpa using hb, by simp⟩

private theorem signedWeight_subinvariant (k : ℕ) {v : State k → ℝ} {r : ℝ}
    (hv : ∀ j, 0 ≤ v j) (hr : ∀ i, r * v i ≤ ∑ j, (contact k i j : ℝ) * v j)
    (s : ℤ) :
    r * signedWeight k v s ≤
      ∑ p : Digit × Digit, signedWeight k v (forwardDisplacement k s p.2 p.1) := by
  classical
  by_cases hs : 0 < signedWeight k v s
  · have hm := ((mem_signedStates _ _).mp (signedWeight_pos_mem_core k hs))
    have hslo : 0 < s.natAbs := by omega
    have hshi : s.natAbs ≤ size k := by unfold size; omega
    let i : State k := ⟨s.natAbs - 1, by omega⟩
    have hi : height i = s.natAbs := by change (s.natAbs - 1) + 1 = s.natAbs; omega
    have hd : s = displacement i ∨ s = -displacement i := by
      unfold displacement
      omega
    rcases hd with h | h
    · rw [h, signedWeight_displacement, signedWeight_row]
      exact hr i
    · rw [h, signedWeight_neg, signedWeight_displacement]
      refine (hr i).trans_eq ?_
      rw [← signedWeight_row]
      rw [← Equiv.sum_comp (Equiv.prodComm Digit Digit)
        (fun p : Digit × Digit =>
          signedWeight k v (forwardDisplacement k (-displacement i) p.2 p.1))]
      apply Finset.sum_congr rfl
      intro p _
      change _ = signedWeight k v (forwardDisplacement k (-displacement i) p.1 p.2)
      rw [show forwardDisplacement k (-displacement i) p.1 p.2 =
        -forwardDisplacement k (displacement i) p.2 p.1 by unfold forwardDisplacement; ring,
        signedWeight_neg]
  · rw [le_antisymm (le_of_not_gt hs) (signedWeight_nonneg k hv s), mul_zero]
    exact Finset.sum_nonneg fun _ _ => signedWeight_nonneg k hv _

theorem exists_folded_radius_weight (k : ℕ) (hk : 0 < k) :
    ∃ v : State k → ℝ, (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧
      ∀ s : ℤ, contactRadius k * signedWeight k v s ≤
        ∑ p : Digit × Digit, signedWeight k v (forwardDisplacement k s p.2 p.1) := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  obtain ⟨v, hv, hpos, hrow⟩ :=
    exists_radius_weight ((Nat.castRingHom ℝ).mapMatrix (contact k))
      (fun _ _ => Nat.cast_nonneg _)
  exact ⟨v, hv, hpos, signedWeight_subinvariant k hv hrow⟩

end

end FrankContact

end

section

set_option autoImplicit false
open scoped Matrix.Norms.Operator ENNReal NNReal
open Filter FrankAbsorption
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

namespace FrankContact

noncomputable section

abbrev SignedCore (k : ℕ) := ↥(contactCoreStates k)

def foldedContactMatrix (k : ℕ) : Matrix (State k) (State k) ℝ :=
  (Nat.castRingHom ℝ).mapMatrix (contact k)

def signedContactMatrix (k : ℕ) : Matrix (SignedCore k) (SignedCore k) ℝ :=
  fun i j => ∑ p : Digit × Digit,
    if forwardDisplacement k i.val p.2 p.1 = j.val then 1 else 0

private theorem size_eq (k : ℕ) : (size k : ℤ) = modulus k / 2 := by
  apply Int.toNat_of_nonneg
  unfold modulus
  omega

private theorem core_natAbs_bounds (k : ℕ) (s : SignedCore k) :
    0 < s.val.natAbs ∧ s.val.natAbs ≤ size k := by
  have h := (mem_signedStates _ _).mp s.property
  unfold contactCoreStates at h
  have hs := size_eq k
  omega

def foldCore (k : ℕ) (s : SignedCore k) : State k :=
  ⟨s.val.natAbs - 1, by have := core_natAbs_bounds k s; omega⟩

theorem foldCore_height (k : ℕ) (s : SignedCore k) : height (foldCore k s) = s.val.natAbs := by
  have := (core_natAbs_bounds k s).1
  change s.val.natAbs - 1 + 1 = s.val.natAbs
  omega

theorem displacement_mem_core (k : ℕ) (i : State k) : displacement i ∈ contactCoreStates k := by
  rw [contactCoreStates, mem_signedStates, ← size_eq]
  have := i.isLt
  unfold displacement height
  omega

private theorem foldCore_surjective (k : ℕ) : Function.Surjective (foldCore k) := by
  intro i
  refine ⟨⟨displacement i, displacement_mem_core k i⟩, ?_⟩
  apply Fin.ext
  change (displacement i).natAbs - 1 = i.val
  rw [displacement, Int.natAbs_natCast]
  rfl

private theorem signedWeight_eq_fold (k : ℕ) (v : State k → ℝ) (s : SignedCore k) :
    signedWeight k v s.val = v (foldCore k s) := by
  classical
  rw [signedWeight, ← foldCore_height k s]
  have h (j : State k) : height (foldCore k s) = height j ↔ j = foldCore k s := by
    unfold height
    exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
  simp [h]

private theorem signedContact_mulVec_fold (k : ℕ) (v : State k → ℝ) (s : SignedCore k) :
    (signedContactMatrix k).mulVec (v ∘ foldCore k) s =
      (foldedContactMatrix k).mulVec v (foldCore k s) := by
  classical
  have hcount : (signedContactMatrix k).mulVec (v ∘ foldCore k) s =
      ∑ p : Digit × Digit, signedWeight k v (forwardDisplacement k s.val p.2 p.1) := by
    simp only [Matrix.mulVec, dotProduct, signedContactMatrix, Finset.sum_mul, Function.comp_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    let t := forwardDisplacement k s.val p.2 p.1
    change (∑ j : SignedCore k, (if t = j.val then (1 : ℝ) else 0) * v (foldCore k j)) =
      signedWeight k v t
    by_cases ht : t ∈ contactCoreStates k
    · rw [Finset.sum_eq_single (⟨t, ht⟩ : SignedCore k)]
      · simpa using (signedWeight_eq_fold k v ⟨t, ht⟩).symm
      · intro b _ hb
        have hne : t ≠ b.val := fun he => hb (Subtype.ext he.symm)
        simp [hne]
      · simp
    · have hz (j : State k) : t.natAbs ≠ height j := by
        intro he
        apply ht
        rw [contactCoreStates, mem_signedStates, ← size_eq]
        have := j.isLt
        unfold height at he
        omega
      have hn (j : SignedCore k) : t ≠ j.val := fun h => ht (h.symm ▸ j.property)
      simp [signedWeight, hz, hn]
  rw [hcount]
  let i := foldCore k s
  change _ = (foldedContactMatrix k).mulVec v i
  have he : height i = s.val.natAbs := foldCore_height k s
  have hsign : s.val = displacement i ∨ s.val = -displacement i := by
    unfold displacement
    omega
  have hfold : (foldedContactMatrix k).mulVec v i = ∑ j, (contact k i j : ℝ) * v j := rfl
  rw [hfold]
  rcases hsign with hs | hs
  · rw [hs, signedWeight_row]
  · rw [hs, ← signedWeight_row]
    rw [← Equiv.sum_comp (Equiv.prodComm Digit Digit)
      (fun p : Digit × Digit => signedWeight k v (forwardDisplacement k (-displacement i) p.2 p.1))]
    apply Finset.sum_congr rfl
    intro p _
    change signedWeight k v (forwardDisplacement k (-displacement i) p.1 p.2) = _
    rw [show forwardDisplacement k (-displacement i) p.1 p.2 =
      -forwardDisplacement k (displacement i) p.2 p.1 by unfold forwardDisplacement; ring,
      signedWeight_neg]

theorem signedContact_pow_mulVec_fold (k n : ℕ) (v : State k → ℝ) (s : SignedCore k) :
    (signedContactMatrix k ^ n).mulVec (v ∘ foldCore k) s =
      (foldedContactMatrix k ^ n).mulVec v (foldCore k s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [show (signedContactMatrix k ^ n).mulVec (v ∘ foldCore k) =
      (foldedContactMatrix k ^ n).mulVec v ∘ foldCore k from funext ih]
    exact signedContact_mulVec_fold k _ s

private theorem signedContact_nonneg (k : ℕ) (i j : SignedCore k) :
    0 ≤ signedContactMatrix k i j := by
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem foldedContact_nonneg (k : ℕ) (i j : State k) :
    0 ≤ foldedContactMatrix k i j := Nat.cast_nonneg _

private theorem rowMass_nnreal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (i : ι) :
    (↑(∑ j, ‖(Complex.ofRealHom.mapMatrix A) i j‖₊) : ℝ) =
      A.mulVec (fun _ => 1) i := by
  simp only [NNReal.coe_sum, coe_nnnorm, Matrix.mulVec, dotProduct, mul_one]
  apply Finset.sum_congr rfl
  intro j _
  change ‖(A i j : ℂ)‖ = A i j
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]

private theorem signedContact_complex_pow_norm (k n : ℕ) :
    ‖Complex.ofRealHom.mapMatrix (signedContactMatrix k) ^ n‖ =
      ‖Complex.ofRealHom.mapMatrix (foldedContactMatrix k) ^ n‖ := by
  classical
  rw [← map_pow, ← map_pow, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  have he (i : SignedCore k) :
      (∑ j, ‖(Complex.ofRealHom.mapMatrix (signedContactMatrix k ^ n)) i j‖₊) =
      ∑ j, ‖(Complex.ofRealHom.mapMatrix (foldedContactMatrix k ^ n)) (foldCore k i) j‖₊ := by
    apply NNReal.eq
    rw [rowMass_nnreal _ (positive_pow _ (signedContact_nonneg k) _),
      rowMass_nnreal _ (positive_pow _ (foldedContact_nonneg k) _)]
    exact signedContact_pow_mulVec_fold k n (fun _ => 1) i
  simp_rw [he]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup
        (f := fun x => ∑ j, ‖(Complex.ofRealHom.mapMatrix (foldedContactMatrix k ^ n)) x j‖₊)
        (Finset.mem_univ (foldCore k i))
  · apply Finset.sup_le
    intro j _
    obtain ⟨i, rfl⟩ := foldCore_surjective k j
    exact Finset.le_sup
      (f := fun x => ∑ j,
        ‖(Complex.ofRealHom.mapMatrix (foldedContactMatrix k ^ n)) (foldCore k x) j‖₊)
      (Finset.mem_univ i)

/-- The spectral radius on the signed core agrees with the folded pair-count radius. -/
theorem signedContactRadius_eq_contactRadius (k : ℕ) (hk : 0 < k) :
    realRadius (signedContactMatrix k) = contactRadius k := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  let : Nonempty (SignedCore k) :=
    ⟨⟨displacement ⟨0, size_pos hk⟩, displacement_mem_core k ⟨0, size_pos hk⟩⟩⟩
  apply tendsto_nhds_unique (gelfand (signedContactMatrix k))
  exact (gelfand (foldedContactMatrix k)).congr
    (fun n => by rw [signedContact_complex_pow_norm])

end

end FrankContact

end
