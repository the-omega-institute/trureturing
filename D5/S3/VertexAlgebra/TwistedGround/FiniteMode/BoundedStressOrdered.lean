/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered bounded-column extraction with three independent filter error payments. -/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
The reflected difference acts on the bra after taking the adjoint. No commutation
between either difference and any shell operator is assumed. The column bounds
are hypotheses; no unbounded generator domain is imposed on the target column.
-/

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered

open ContinuousLinearMap

variable {D F : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem comp_bound {A B E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : B →L[ℂ] E) (S : A →L[ℂ] B) {a b : ℝ}
    (hT : ‖T‖ ≤ a) (hS : ‖S‖ ≤ b) : ‖T.comp S‖ ≤ a * b :=
  (T.opNorm_comp_le S).trans
    (mul_le_mul hT hS (norm_nonneg _) ((norm_nonneg _).trans hT))

/-- The actually ordered bounded approximation, with the outer filter used twice. -/
def approximation (Z : D →L[ℂ] F) (F0 F1 Es Dt : F →L[ℂ] F) : D →L[ℂ] D :=
  Z.adjoint.comp (F0.comp (Es.comp (F1.comp (Dt.comp (F0.comp Z)))))

/-- Replacing all three filters costs three errors before any column approximation. -/
private theorem ordered_filter_error
    (Z : D →L[ℂ] F) (P Q F0 F1 Es Dt : F →L[ℂ] F)
    {C δ s t : ℝ}
    (hZ : ‖Z‖ ≤ C) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hF0 : ‖F0‖ ≤ 1) (hF1 : ‖F1‖ ≤ 1)
    (h0 : ‖F0 - P‖ ≤ δ) (h1 : ‖F1 - Q‖ ≤ δ)
    (hEs : ‖Es‖ ≤ 1 / s) (hDt : ‖Dt‖ ≤ 1 / t) :
    ‖approximation Z F0 F1 Es Dt - approximation Z P Q Es Dt‖ ≤
      3 * C ^ 2 * δ / (s * t) := by
  let A0 := approximation Z F0 F1 Es Dt
  let A1 := Z.adjoint.comp (P.comp (Es.comp (F1.comp (Dt.comp (F0.comp Z)))))
  let A2 := Z.adjoint.comp (P.comp (Es.comp (Q.comp (Dt.comp (F0.comp Z)))))
  let A3 := approximation Z P Q Es Dt
  have hZa : ‖Z.adjoint‖ ≤ C := by simpa using hZ
  have e0 : ‖A0 - A1‖ ≤ C * (δ * (1 / s * (1 * (1 / t * (1 * C))))) := by
    have he : A0 - A1 =
        Z.adjoint.comp ((F0 - P).comp (Es.comp (F1.comp (Dt.comp (F0.comp Z))))) := by
      simp only [A0, A1, approximation, sub_comp, comp_sub]
    rw [he]
    exact comp_bound _ _ hZa (comp_bound _ _ h0 (comp_bound _ _ hEs
      (comp_bound _ _ hF1 (comp_bound _ _ hDt (comp_bound _ _ hF0 hZ)))))
  have e1 : ‖A1 - A2‖ ≤ C * (1 * (1 / s * (δ * (1 / t * (1 * C))))) := by
    have he : A1 - A2 =
        Z.adjoint.comp (P.comp (Es.comp ((F1 - Q).comp (Dt.comp (F0.comp Z))))) := by
      simp only [A1, A2, sub_comp, comp_sub]
    rw [he]
    exact comp_bound _ _ hZa (comp_bound _ _ hP (comp_bound _ _ hEs
      (comp_bound _ _ h1 (comp_bound _ _ hDt (comp_bound _ _ hF0 hZ)))))
  have e2 : ‖A2 - A3‖ ≤ C * (1 * (1 / s * (1 * (1 / t * (δ * C))))) := by
    have he : A2 - A3 =
        Z.adjoint.comp (P.comp (Es.comp (Q.comp (Dt.comp ((F0 - P).comp Z))))) := by
      simp only [A2, A3, approximation, sub_comp, comp_sub]
    rw [he]
    exact comp_bound _ _ hZa (comp_bound _ _ hP (comp_bound _ _ hEs
      (comp_bound _ _ hQ (comp_bound _ _ hDt (comp_bound _ _ h0 hZ)))))
  calc
    ‖A0 - A3‖ ≤ ‖A0 - A1‖ + ‖A1 - A3‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖A0 - A1‖ + (‖A1 - A2‖ + ‖A2 - A3‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub A1 A2 A3)
    _ ≤ C * (δ * (1 / s * (1 * (1 / t * (1 * C))))) +
        (C * (1 * (1 / s * (δ * (1 / t * (1 * C)))))) +
         C * (1 * (1 / s * (1 * (1 / t * (δ * C))))) := by
      simpa only [add_assoc] using add_le_add e0 (add_le_add e1 e2)
    _ = 3 * C ^ 2 * δ / (s * t) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The full ordered weak-column bound, valid also for singular coefficient Grams.
The coefficient Hilbert space need not be finite-dimensional. -/
theorem bounded_column_extraction
    (Z BY LY : D →L[ℂ] F) (P Q F0 F1 Es Dt : F →L[ℂ] F)
    {C C0 δ kA kB bB l s t : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hEsSA : IsSelfAdjoint Es)
    (hZ : ‖Z‖ ≤ C)
    (hF0 : ‖F0‖ ≤ 1) (hF1 : ‖F1‖ ≤ 1)
    (h0 : ‖F0 - P‖ ≤ δ) (h1 : ‖F1 - Q‖ ≤ δ)
    (hEs : ‖Es‖ ≤ 1 / s) (hDt : ‖Dt‖ ≤ 1 / t)
    (hB : ‖Es.comp (P.comp Z) - BY‖ ≤ kB * s ^ 2)
    (hBY : ‖BY‖ ≤ bB)
    (hA : ‖Q.comp (Dt.comp (P.comp Z)) - LY‖ ≤ kA * t ^ 2 * C0)
    (hLY : ‖LY‖ ≤ l * C0) :
    ‖approximation Z F0 F1 Es Dt - BY.adjoint.comp LY‖ ≤
      3 * C ^ 2 * δ / (s * t) +
      kB * s ^ 2 * (l + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0 := by
  let V := Q.comp (Dt.comp (P.comp Z))
  let W := Es.comp (P.comp Z)
  have hV : ‖V‖ ≤ (l + kA * t ^ 2) * C0 := by
    calc
      ‖V‖ = ‖(V - LY) + LY‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - LY‖ + ‖LY‖ := norm_add_le _ _
      _ ≤ kA * t ^ 2 * C0 + l * C0 := add_le_add hA hLY
      _ = (l + kA * t ^ 2) * C0 := by ring
  have hW : ‖W.adjoint - BY.adjoint‖ ≤ kB * s ^ 2 := by
    simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hB
  have hBYa : ‖BY.adjoint‖ ≤ bB := by simpa using hBY
  have hcol : ‖W.adjoint.comp V - BY.adjoint.comp LY‖ ≤
      kB * s ^ 2 * (l + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0 := by
    have he : W.adjoint.comp V - BY.adjoint.comp LY =
        (W.adjoint - BY.adjoint).comp V + BY.adjoint.comp (V - LY) := by
      simp only [sub_comp, comp_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖(W.adjoint - BY.adjoint).comp V‖ + ‖BY.adjoint.comp (V - LY)‖ :=
        norm_add_le _ _
      _ ≤ (kB * s ^ 2) * ((l + kA * t ^ 2) * C0) +
          bB * (kA * t ^ 2 * C0) :=
        add_le_add (comp_bound _ _ hW hV) (comp_bound _ _ hBYa hA)
      _ = _ := by ring
  have he : approximation Z P Q Es Dt = W.adjoint.comp V := by
    simp only [approximation, W, V, adjoint_comp,
      hP.isSelfAdjoint.adjoint_eq, hEsSA.adjoint_eq, comp_assoc]
  calc
    _ ≤ ‖approximation Z F0 F1 Es Dt - approximation Z P Q Es Dt‖ +
        ‖approximation Z P Q Es Dt - BY.adjoint.comp LY‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * C ^ 2 * δ / (s * t) +
        (kB * s ^ 2 * (l + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0) := by
      apply add_le_add
      · exact ordered_filter_error Z P Q F0 F1 Es Dt hZ
          (IsStarProjection.norm_le P hP) (IsStarProjection.norm_le Q hQ) hF0 hF1 h0 h1 hEs hDt
      · simpa only [he] using hcol
    _ = _ := by ring

#print axioms bounded_column_extraction

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered
