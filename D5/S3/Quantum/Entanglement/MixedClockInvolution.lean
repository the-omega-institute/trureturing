/- GID: D5/S3/Quantum/Entanglement/MixedClockInvolution
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/MixedClockInvolution
   mirror-E: none(waiver:arbitrary-finite-dimension)
   anchors: []
   utility: none
   digest: For a controlled unitary involution, a two-path state with a mixed clock is separable exactly when its partial transpose is positive, equivalently when a clock operator difference is positive. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker
open D5.S3.Resource.CompositeCones
open D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity

namespace D5.S3.Quantum.Entanglement.MixedClockInvolution
variable {d : ℕ}
abbrev Clock (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Balanced paths after control by I or U and a real remaining visibility t.
For a trace-one clock A this includes the density-operator normalization. -/
def joint (A U : Clock d) (t : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  fun i j => (2:ℂ)⁻¹ * (if i.1 = 0 then
    if j.1 = 0 then A else (t:ℂ) • (A * U)
    else if j.1 = 0 then (t:ℂ) • (U * A) else U * A * U) i.2 j.2

private theorem compress (A U : Clock d) (t : ℝ) (hU : Uᴴ = U) (hUU : U * U = 1)
    (hp : ((partialTranspose (joint A U t))ᵀ).PosSemidef) :
    (A - (t:ℂ) • (U * A * U)).PosSemidef := by
  let ix : Fin d ⊕ Fin d → Fin 2 × Fin d := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  have eq : ((partialTranspose (joint A U t))ᵀ).submatrix ix ix =
      (2:ℂ)⁻¹ • fromBlocks A ((t:ℂ) • (U*A)) ((t:ℂ) • (A*U)) (U*A*U) := by
    ext (i|i) (j|j) <;> rfl
  have hh := (hp.submatrix ix).mul_mul_conjTranspose_same (fromCols (1 : Clock d) (-U))
  rw [eq, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows] at hh
  simp only [one_mul,mul_one,conjTranspose_one,conjTranspose_neg,hU,neg_mul,mul_neg,
    Matrix.mul_smul,Matrix.smul_mul, add_mul] at hh
  simp only [← Matrix.mul_assoc, hUU, one_mul] at hh
  rw [show A*U*U = A by rw [Matrix.mul_assoc,hUU,mul_one]] at hh
  convert hh using 1
  module

private def twist (z : ℂ) (U A : Clock d) : Clock d :=
  (1 + z • U) * A * (1 + z • U)ᴴ

private theorem twist_expand (z : ℂ) (U A : Clock d) (hU : Uᴴ = U) :
    twist z U A = A + z • (U*A) + star z • (A*U) + (z * star z) • (U*A*U) := by
  simp only [twist,conjTranspose_add,conjTranspose_smul,conjTranspose_one,hU,add_mul,mul_add,
    one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  module

private def pathKet (v : Fin 2 → ℂ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  w • vecMulVec v (star v)

private theorem pathKet_pos (v : Fin 2 → ℂ) (w : ℂ) (hw : 0 ≤ w) : (pathKet v w).PosSemidef :=
  (posSemidef_vecMulVec_self_star v).smul hw

/-- Six positive product terms in the path Z, X and Y eigenbases.
All denominators involve only 1+t, including at full visibility. -/
private theorem decompose (A U : Clock d) (t : ℝ) (ht : 0 ≤ t) (hA : A.PosSemidef)
    (hU : Uᴴ = U) (hUU : U * U = 1) (hc : (A - (t:ℂ) • (U*A*U)).PosSemidef) :
    separableCone (joint A U t) := by
  let C := A - (t:ℂ) • (U*A*U)
  let P : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![pathKet ![1,0] (1 / (2*(1+t:ℂ))),pathKet ![0,1] (1 / (2*(1+t:ℂ))),
      pathKet ![1,1] (t/8),pathKet ![1,-1] (t/8),
      pathKet ![1,-Complex.I] (t/(8*(1+t:ℂ))),pathKet ![1,Complex.I] (t/(8*(1+t:ℂ)))]
  let Q : Fin 6 → Clock d :=
    ![C, U*C*U, twist 1 U A, twist (-1) U A, twist Complex.I U C, twist (-Complex.I) U C]
  have hd : (1+(t:ℂ)) ≠ 0 := by exact_mod_cast (show 1+t ≠ 0 by linarith)
  refine ⟨6,P,Q,?_,?_⟩
  · have he : (U*C*U).PosSemidef := by simpa only [hU] using hc.mul_mul_conjTranspose_same U
    have wz : 0 ≤ (1 / (2 * (1 + (t:ℂ)))) := by
      exact_mod_cast (show (0:ℝ) ≤ 1 / (2 * (1+t)) by positivity)
    have wx : 0 ≤ ((t:ℂ) / 8) := by
      exact_mod_cast (show (0:ℝ) ≤ t / 8 by positivity)
    have wy : 0 ≤ ((t:ℂ) / (8 * (1+(t:ℂ)))) := by
      exact_mod_cast (show (0:ℝ) ≤ t / (8 * (1+t)) by positivity)
    have htw (z : ℂ) {R : Clock d} (hR : R.PosSemidef) :
        (twist z U R).PosSemidef := hR.mul_mul_conjTranspose_same _
    intro i
    fin_cases i
    · exact ⟨pathKet_pos _ _ wz,hc⟩
    · exact ⟨pathKet_pos _ _ wz,he⟩
    · exact ⟨pathKet_pos _ _ wx,htw _ hA⟩
    · exact ⟨pathKet_pos _ _ wx,htw _ hA⟩
    · exact ⟨pathKet_pos _ _ wy,htw _ hc⟩
    · exact ⟨pathKet_pos _ _ wy,htw _ hc⟩
  · have red₁ : U * C = U*A - (t:ℂ) • (A*U) := by
      simp only [C,mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,hUU,one_mul]
    have red₂ : C * U = A*U - (t:ℂ) • (U*A) := by
      simp only [C,sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hUU,mul_one]
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;>
      simp [joint,Fin.sum_univ_succ,P,Q,pathKet,vecMulVec,twist_expand,hU,red₁,red₂,
        Matrix.smul_apply,smul_eq_mul] <;>
      simp only [C,sub_mul,Matrix.smul_mul,Matrix.mul_assoc A U U,hUU,mul_one,
        Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul] <;>
      field_simp [hd] <;> ring_nf <;> try (simp [Complex.I_sq]; ring)

/-- At every physical visibility, positivity of the path partial transpose and
separability each characterize the same clock-order inequality. -/
theorem ppt_separable_iff (A U : Clock d) (t : ℝ) (ht : 0 ≤ t) (_ht1 : t ≤ 1)
    (hA : A.PosSemidef) (hU : Uᴴ = U) (hUU : U * U = 1) :
    (((partialTranspose (joint A U t))ᵀ).PosSemidef ↔ (A - (t:ℂ) • (U*A*U)).PosSemidef) ∧
    (separableCone (joint A U t) ↔ (A - (t:ℂ) • (U*A*U)).PosSemidef) := by
  have sp : separableCone (joint A U t) → ((partialTranspose (joint A U t))ᵀ).PosSemidef :=
    fun h => posSemidef_transpose_iff.mpr (separableCone_partialTranspose_posSemidef h)
  have pc := compress A U t hU hUU
  have cs := decompose A U t ht hA hU hUU
  exact ⟨⟨pc,sp ∘ cs⟩,⟨pc ∘ sp,cs⟩⟩

end D5.S3.Quantum.Entanglement.MixedClockInvolution
