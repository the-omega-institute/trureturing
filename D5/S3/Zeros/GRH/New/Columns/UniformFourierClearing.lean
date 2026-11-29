/- GID: D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Columns/UniformFourierClearing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform scalar clears the stage-zero N-adic Fourier powers. -/

-- The Fourier reset calculation is adapted from lsernau/grh-lean, grh-compact,
-- src/New/Seesaw/LiftCharacters.lean at 72fead102f663d5c7a407964a13dc0cf9d977207.
-- Apache 2.0 notices: docs/reports/third-party/grh-lean/.
import D5.S3.Zeros.GRH.New.Seesaw.LiftCharacters

/-! A uniform scalar controls the diagonal N-adic weights and every Fourier iterate. -/

set_option autoImplicit false

noncomputable section

open Finset Fintype Gf IsSplitLevel Matrix NeZero Valued WithZero Equiv

variable {P} (D : Data P) [PadicPlace D.N]
  [l : IsSplitLevel D.nonInducedPlaces D.N]

set_option maxHeartbeats 4000000 in
-- Normalize the full Schur matrix at the stage-zero weight.
/-- Each stage-zero diagonal weight is cleared by the same scalar N^(fa). -/
lemma Data.weylGauge_pow_le_diagN (S : Finset (FinPlace D.E))
    (g : Gf D.E (D.X 0)) (ξ : WeylIndex (D.X 0) D.κ → ℂ) :
    weylGauge D.κ (D.lastEntry 0) g ((D.N : ℂ) ^ (D.f * D.a) • ξ) ≤
      weylGauge D.κ (D.lastEntry 0)
        (g * (l.embedGL (diagN (D.InitIndex 0) S))⁻¹) ξ := by
  classical
  let e (i : WeylIndex (D.X 0) D.κ) :=
    ∑ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then tableauWeight i τ (.inr ()) else 0
  have he i : e i ≤ D.f * D.a := by
    calc
      e i ≤ ∑ τ : D.Φ, ∑ a : D.X 0, tableauWeight i τ a := by
        apply sum_le_sum
        intro τ _
        split_ifs
        · exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
        · exact Nat.zero_le _
      _ ≤ ∑ _τ : D.Φ, D.a := by
        exact sum_le_sum fun τ _ ↦ (sum_tableauWeight i τ).trans_le
          (D.sum_height_mul_kappa_le τ)
      _ = D.f * D.a := by simp [Data.f, numInfPlaces]
  let z := weylRep D.κ (D.lastEntry 0) (fun τ ↦
    .map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.1) *ᵥ ιₚ ∘ ξ
  have hd : weylGauge D.κ (D.lastEntry 0)
      (g * (l.embedGL (diagN (D.InitIndex 0) S))⁻¹) ξ =
      ‖(diagonal fun i ↦ (D.N : ℂ_[D.N]) ^ e i) *ᵥ z‖ := by
    have hdiag : weylRep D.κ (D.lastEntry 0) (fun τ ↦
        .map (adeleExtension (weightEmbedding ιₚ τ))
          (l.embedGL (diagN (D.InitIndex 0) S)).1) =
        diagonal fun i ↦ (D.N : ℂ_[D.N]) ^ e i := by
      have hp (i : WeylIndex (D.X 0) D.κ) :
          (∏ τ : D.Φ, (if star (D.inducedPlace τ) ∈ S then (D.N : ℂ_[D.N]) else 1) ^
            tableauWeight i τ (.inr ())) = (D.N : ℂ_[D.N]) ^ e i := by
        calc
          _ = ∏ τ : D.Φ, (D.N : ℂ_[D.N]) ^
              (if star (D.inducedPlace τ) ∈ S then tableauWeight i τ (.inr ()) else 0) := by
            apply Finset.prod_congr rfl
            intro τ _
            split_ifs <;> simp_all
          _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
      simpa [weylRep, Data.lastEntry, Data.adeleExtension_map_diagN,
        schur_diagonal, Fintype.prod_sum_type, apply_ite]
        using congrArg Matrix.diagonal (funext hp)
    let A : D.Φ → GL (D.X 0) ℂ_[D.N] := fun τ ↦
      .map (adeleExtension (weightEmbedding ιₚ τ)) (l.embedGL (diagN (D.InitIndex 0) S)).1
    let B : D.Φ → GL (D.X 0) ℂ_[D.N] := fun τ ↦
      .map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.1
    have hm : (fun τ : D.Φ ↦ .map (adeleExtension (weightEmbedding ιₚ τ))
        (g * (l.embedGL (diagN (D.InitIndex 0) S))⁻¹)⁻¹.1) = A * B := by
      funext τ
      simp [A, B]
    unfold weylGauge
    rw [hm, map_mul, ← Matrix.mulVec_mulVec]
    change ‖weylRep D.κ (D.lastEntry 0) A *ᵥ z‖ = _
    simpa [A] using congrArg (fun M ↦ ‖M *ᵥ z‖) hdiag
  rw [weylGauge_smul, hd]
  change ‖ιₚ ((D.N : ℂ) ^ (D.f * D.a))‖ * ‖z‖ ≤ _
  rw [← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  calc
    ‖(ιₚ ((D.N : ℂ) ^ (D.f * D.a)) • z) i‖ =
        ‖(D.N : ℂ_[D.N])‖ ^ (D.f * D.a) * ‖z i‖ := by simp [norm_mul]
    _ ≤ ‖(D.N : ℂ_[D.N])‖ ^ e i * ‖z i‖ := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one.le (he i)) (norm_nonneg _)
    _ = ‖((diagonal fun k ↦ (D.N : ℂ_[D.N]) ^ e k) *ᵥ z) i‖ := by
      simp [mulVec_diagonal, norm_mul]
    _ ≤ _ := norm_le_pi_norm _ i

set_option maxHeartbeats 4000000 in
-- Expand the finite Fourier sum in the stage-zero representation.
/-- Uniform clearing of every power of the actual unnormalized Fourier operator. -/
lemma Data.pow_smul_fourierOp_pow_mem_integralFormsAt (j : ℕ) {φ : D.Stage 0}
    (hφ : φ ∈ integralFormsAt D.Column 1) :
    (D.N : ℂ) ^ ((j + 1) * (D.f * D.a)) •
        (fourierOp (D.nonInducedRep 0) ^ j) φ ∈
      integralFormsAt D.Column (D.diagPointN 0) := by
  classical
  have clear {S : Finset (FinPlace D.E)} {ψ : D.Stage 0}
      (h : ψ ∈ integralFormsAt D.Column
        (D.diagPointN 0 * (l.embedGL (diagN (D.InitIndex 0) S))⁻¹)) :
      (D.N : ℂ) ^ (D.f * D.a) • ψ ∈ integralFormsAt D.Column (D.diagPointN 0) := by
    refine ⟨D.Column.smul_mem _ h.1, fun g ↦ ?_⟩
    exact (D.weylGauge_pow_le_diagN S (g * D.diagPointN 0) (ψ.1 g)).trans
      (by simpa [mul_assoc] using h.2 g)
  have step {ψ : D.Stage 0} (h : ψ ∈ integralFormsAt D.Column (D.diagPointN 0)) :
      (D.N : ℂ) ^ (D.f * D.a) • fourierOp (D.nonInducedRep 0) ψ ∈
        integralFormsAt D.Column (D.diagPointN 0) := by
    apply clear (S := D.nonInducedPlaces)
    refine ⟨D.fourierOp_mem_column h.1, ?_⟩
    intro g
    conv in fourierOp .. => unfold fourierOp
    simp
    apply weylGauge_sum_le
    · simp
    · intros
      erw [weylGauge_smul, P.norm_map_psi₀,
        ← weylGauge_mul _ (mem_integralAbove_of_inclGL_eq (l.atPlaces_embedGL _).symm)]
      simpa [Data.conjEmbedGL, ← mul_assoc] using! h.2 (_ / D.diagPointN 0)
  induction j with
  | zero =>
      have h0 : (D.N : ℂ) ^ (D.f * D.a) • φ ∈
          integralFormsAt D.Column (D.diagPointN 0) := by
        apply clear (S := D.piPlaces) (ψ := φ)
        simpa only [Data.diagPointN, mul_inv_cancel] using! hφ
      simpa only [Nat.zero_add, one_mul, pow_zero, Module.End.one_apply] using! h0
  | succ j ih =>
      have hexp : (j + 1 + 1) * (D.f * D.a) =
          D.f * D.a + (j + 1) * (D.f * D.a) := by
        simp only [Nat.add_mul, one_mul]
        omega
      rw [hexp, pow_add, mul_smul,
        pow_succ' (fourierOp (D.nonInducedRep 0)) j, Module.End.mul_apply]
      simpa only [map_smul] using! (step ih)
