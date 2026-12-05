/- GID: D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.claim; result=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result; claim=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.claim
   digest: A real midpoint example whose sign counts exclude every dilation. -/

import D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem9
open BanakhRavsky

private def paperIntegers (n : ℕ) : Finset ℤ :=
  ((Finset.range n).image (fun j => (2 : ℤ) ^ j)) ∪
    ((Finset.range n).image (fun j => (2 : ℤ) ^ j - (2 : ℤ) ^ n + 1))

/-- Example 3, embedded from the integers into the reals. -/
def paperSet (n : ℕ) : Finset ℝ := (paperIntegers n).map intToReal

/-- Scalar multiplication as a finite-set image, including the case of zero scale. -/
noncomputable def dilate (D : Finset ℝ) (r : ℝ) : Finset ℝ := by
  classical
  exact D.image (fun x => x * r)

/-- Banakh and Ravsky, Problem 9. -/
def claim : Prop :=
  ∀ (D : Finset ℝ) (n : ℕ), Decomposable D → 2 ≤ n → z D = n →
    (n : ℝ) = (D.card : ℝ) / 2 → ∃ r : ℝ, D = dilate (paperSet n) r

private noncomputable def positiveCount (D : Finset ℝ) : ℕ := by
  classical
  exact (D.filter fun x => 0 < x).card

private theorem positiveCount_map (D : Finset ℤ) :
    positiveCount (D.map intToReal) = (D.filter fun x => 0 < x).card := by
  classical
  rw [positiveCount, Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp [Function.comp_def, intToReal]

private theorem positiveCount_AReal : positiveCount (AReal 1) = 5 := by
  rw [AReal, positiveCount_map]
  decide

private theorem positiveCount_dilate (r : ℝ) : positiveCount (dilate (paperSet 4) r) ≤ 4 := by
  classical
  by_cases hr0 : r = 0
  · subst r
    simp [positiveCount, dilate, Finset.filter_image]
  have hinj : Function.Injective (fun x : ℝ => x * r) :=
    fun _ _ h => (mul_right_cancel₀ hr0 h)
  rw [positiveCount, dilate, Finset.filter_image, Finset.card_image_of_injective _ hinj,
    paperSet, Finset.filter_map, Finset.card_map]
  have count (p : ℤ → Prop) [DecidablePred p]
      (hp : ∀ x : ℤ, (0 : ℝ) < intToReal x * r ↔ p x) :
      ((paperIntegers 4).filter ((fun x : ℝ => 0 < x * r) ∘ intToReal)).card =
        ((paperIntegers 4).filter p).card := by
    congr 1
    ext x
    simp [hp x]
  rcases lt_or_gt_of_ne hr0 with hr | hr
  · rw [count (fun x => x < 0) (fun x => by
      rw [mul_pos_iff]
      simp [intToReal, hr, not_lt.mpr hr.le])]
    decide
  · rw [count (fun x => 0 < x) (fun x => by
      rw [mul_pos_iff_of_pos_right hr]
      simp [intToReal])]
    decide

private theorem no_dilation (r : ℝ) : AReal 1 ≠ dilate (paperSet 4) r := by
  intro heq
  have h := positiveCount_dilate r
  rw [← heq, positiveCount_AReal] at h
  omega

theorem result : ¬ claim := by
  intro h
  obtain ⟨hDec, hCard, hMin⟩ := (construction (k := 1) (by decide)).2
  obtain ⟨r, hr⟩ := h (AReal 1) 4 hDec (by decide) hMin (by norm_num [hCard])
  exact no_dilation r hr

end D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem9
