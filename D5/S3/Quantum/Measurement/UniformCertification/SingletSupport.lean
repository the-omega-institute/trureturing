/- GID: D5/S3/Quantum/Measurement/UniformCertification/SingletSupport
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/SingletSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weight-three support in the computational and Walsh bases lies in the singlet span. -/

import D5.S3.Quantum.Measurement.UniformCertification.SixQubitData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix

/-- The Hamming weight of a computational basis label. -/
def weight (b : Bits 6) : ℕ := ∑ i, (b i).val

/-- The unnormalized six-qubit Walsh transform. -/
def walsh : Matrix (Bits 6) (Bits 6) ℚ :=
  of fun b c => (-1) ^ (∑ i, (b i).val * (c i).val)

private abbrev bitLabel : Fin 64 ≃ Bits 6 := (finFunctionFinEquiv (m := 2) (n := 6)).symm

private def triples : Fin 20 → Fin 64 :=
  ![7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

private def excluded : Fin 15 → Fin 64 :=
  ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20]

private def recoveryRows : Fin 5 → Fin 64 := ![7, 11, 35, 49, 41]

private def recovery : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, 0, 0, 1, 1; 0, 0, 0, 1, 0; 0, 0, -1, 0, 0; 1, 1, 0, 0, 0; 1, 0, 0, 0, 0]

private def remainder : Matrix (Fin 20) (Fin 15) ℚ :=
  (1 / 4 : ℚ) •
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0;
    1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, 0, -1, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1;
    -1, 0, 0, -1, 0, -1, -1, 0, -1, -1, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, -1, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 0;
    -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, -1, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def A : Matrix (Fin 20) (Fin 5) ℚ :=
  of fun i j => singletColumns (bitLabel (triples i)) j

private def B : Matrix (Fin 5) (Fin 20) ℚ :=
  of fun i j => if recoveryRows i = triples j then 1 else 0

private def C : Matrix (Fin 15) (Fin 20) ℚ :=
  of fun i j => walsh (bitLabel (excluded i)) (bitLabel (triples j))

set_option maxRecDepth 100000 in
private lemma reconstruction : A * recovery * B + remainder * C = 1 := by
  ext i j
  have row : ∀ k : Fin 400,
      (A * recovery * B + remainder * C) ((finProdFinEquiv (m := 20) (n := 20)).symm k).1
        ((finProdFinEquiv (m := 20) (n := 20)).symm k).2 =
      (1 : Matrix (Fin 20) (Fin 20) ℚ) ((finProdFinEquiv (m := 20) (n := 20)).symm k).1
        ((finProdFinEquiv (m := 20) (n := 20)).symm k).2 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, A, B, C,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, remainder]
    decide +kernel
  have h := row ((finProdFinEquiv (m := 20) (n := 20)) (i, j))
  rwa [Equiv.symm_apply_apply] at h

private lemma excluded_weight (i : Fin 15) : weight (bitLabel (excluded i)) ≠ 3 := by
  revert i
  decide +kernel

private lemma off_weight_columns (b : Bits 6) (hb : weight b ≠ 3) (j : Fin 5) :
    singletColumns b j = 0 := by
  have h : ∀ i : Fin 64, weight (bitLabel i) ≠ 3 →
      ∀ j : Fin 5, singletColumns (bitLabel i) j = 0 := by decide +kernel
  simpa using h (bitLabel.symm b) (by simpa) j

private lemma triples_injective : Function.Injective triples := by
  intro i j h
  have verified : ∀ a b : Fin 20, triples a = triples b → a = b := by decide +kernel
  exact verified i j h

private lemma triples_cover (b : Bits 6) (hb : weight b = 3) :
    ∃ j : Fin 20, bitLabel (triples j) = b := by
  have h : ∀ i : Fin 64, weight (bitLabel i) = 3 → ∃ j : Fin 20, triples j = i := by
    decide +kernel
  obtain ⟨j, hj⟩ := h (bitLabel.symm b) (by simpa)
  exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩

private noncomputable abbrev castRat := algebraMap ℚ ℂ

/-- Weight-three support in both bases forces a complex amplitude into the singlet span. -/
theorem singlet_span (v : Bits 6 → ℂ)
    (hz : ∀ b, weight b ≠ 3 → v b = 0)
    (hx : ∀ b, weight b ≠ 3 → (walsh.map castRat *ᵥ v) b = 0) :
    ∃ z : Fin 5 → ℂ, columns *ᵥ z = v := by
  let y : Fin 20 → ℂ := fun i => v (bitLabel (triples i))
  have hCy : C.map castRat *ᵥ y = 0 := by
    funext i
    rw [Pi.zero_apply, ← hx _ (excluded_weight i)]
    change ∑ j : Fin 20, castRat (C i j) * y j =
      ∑ b : Bits 6, castRat (walsh (bitLabel (excluded i)) b) * v b
    let embed : Fin 20 ↪ Bits 6 :=
      ⟨fun j => bitLabel (triples j), fun _ _ h => triples_injective (bitLabel.injective h)⟩
    let f (b : Bits 6) := castRat (walsh (bitLabel (excluded i)) b) * v b
    change (∑ j : Fin 20, f (embed j)) = _
    rw [← Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hwt : weight b ≠ 3 := by
      intro h
      obtain ⟨j, hj⟩ := triples_cover b h
      exact hb (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp [f, hz b hwt]
  let z := recovery.map castRat *ᵥ (B.map castRat *ᵥ y)
  have hrec := congrArg (fun M : Matrix (Fin 20) (Fin 20) ℚ => M.map castRat *ᵥ y)
    reconstruction
  change ((A * recovery * B + remainder * C).map castRat *ᵥ y) =
    (1 : Matrix (Fin 20) (Fin 20) ℚ).map castRat *ᵥ y at hrec
  have hmapped : (A * recovery * B + remainder * C).map castRat =
      A.map castRat * recovery.map castRat * B.map castRat +
        remainder.map castRat * C.map castRat := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    exact map_add castRat _ _
  rw [hmapped, Matrix.map_one _ (map_zero castRat) (map_one castRat), Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCy, Matrix.mulVec_zero, add_zero,
    Matrix.one_mulVec] at hrec
  refine ⟨z, funext fun b => ?_⟩
  by_cases hb : weight b = 3
  · obtain ⟨j, rfl⟩ := triples_cover b hb
    exact congrFun hrec j
  · simp [hz b hb, Matrix.mulVec, dotProduct, columns, off_weight_columns b hb]

/-- The singlet columns vanish on labels outside weight three. -/
theorem target_support (b : Bits 6) (hb : weight b ≠ 3) : targetNumerator b = 0 := by
  simp [targetNumerator, Matrix.mulVec, dotProduct, off_weight_columns b hb]

end D5.S3.Quantum.Measurement.UniformCertification
