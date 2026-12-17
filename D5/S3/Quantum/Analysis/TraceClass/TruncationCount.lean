/- GID: D5/S3/Quantum/Analysis/TraceClass/TruncationCount
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/TruncationCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Hilbert–Schmidt count from two truncation errors. -/

module

public import D5.S3.Quantum.Analysis.TraceClass.HilbertSchmidt
import Mathlib.Tactic.Linarith

/-! Two norm-error estimates yield a count of orthonormal modes via a Hilbert–Schmidt sum. -/

public section

set_option autoImplicit false

namespace HilbertSchmidt

/-- A pre-truncation error and a post-truncation error give a common retained norm,
and the Hilbert–Schmidt square sum bounds the resulting finite mode count. -/
theorem card_mul_sq_retention_le_tsum
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] {w : Set H} (h : HilbertBasis w ℂ H)
    (v : ι → H) (hv : Orthonormal ℂ v) (U P Q : H →L[ℂ] H)
    (hU : ‖U‖ ≤ 1) (hP : ‖P‖ ≤ 1) (a b : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hunit : ∀ i, ‖U (v i)‖ = 1) (hpre : ∀ i, ‖v i - Q (v i)‖ ≤ a)
    (hpost : ∀ i, ‖U (v i) - P (U (v i))‖ ≤ b)
    (hs : Summable (fun j => ‖(P.comp (U.comp Q)) (h j)‖ ^ 2)) :
    (Fintype.card ι : ℝ) * (1 - a - b) ^ 2 ≤
      ∑' j, ‖(P.comp (U.comp Q)) (h j)‖ ^ 2 := by
  classical
  let S := P.comp (U.comp Q)
  have retained (i : ι) : 1 - a - b ≤ ‖S (v i)‖ := by
    have hdiff : ‖P (U (v i)) - S (v i)‖ ≤ a := by
      change ‖P (U (v i)) - P (U (Q (v i)))‖ ≤ a
      rw [← map_sub, ← map_sub]
      simpa only [one_mul] using
        P.le_of_opNorm_le_of_le hP (U.le_of_opNorm_le_of_le hU (hpre i))
    have h₁ := norm_le_norm_sub_add (U (v i)) (P (U (v i)))
    have h₂ := norm_le_norm_sub_add (P (U (v i))) (S (v i))
    linarith [hunit i, hpost i]
  obtain ⟨z, c, hz, hc⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let e : ι ↪ z :=
    ⟨fun i => ⟨v i, hz ⟨i, rfl⟩⟩,
      fun _ _ hij => hv.linearIndependent.injective (congrArg Subtype.val hij)⟩
  have hsum := hasSum_norm_sq_apply_of_basis (S := S) h c hs
  calc
    (Fintype.card ι : ℝ) * (1 - a - b) ^ 2 = ∑ _i : ι, (1 - a - b) ^ 2 := by simp
    _ ≤ ∑ i : ι, ‖S (v i)‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by linarith) (retained i) 2)
    _ = ∑ j ∈ Finset.univ.map e, ‖S (c j)‖ ^ 2 := by
      rw [Finset.sum_map]
      simp only [hc]
      rfl
    _ ≤ ∑' j : z, ‖S (c j)‖ ^ 2 :=
      hsum.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ = ∑' j, ‖S (h j)‖ ^ 2 := hsum.tsum_eq

end HilbertSchmidt
