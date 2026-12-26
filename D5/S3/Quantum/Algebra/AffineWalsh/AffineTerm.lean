/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineTerm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed composition and full-word XOR terms preserve equality of input multipliers. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import Init.Data.Fin.Bitwise

/-! Fixed terms preserve equality of multipliers even when their shifts differ. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm

open FiniteAffine

/-- A fixed finite expression with arbitrary affine literals and full-word XOR. -/
inductive Term (ι : Type*) where
  | var (name : ι)
  | literal (value : Affine)
  | comp (g f : Term ι)
  | xor (g f : Term ι)

namespace Term

/-- Composition evaluates its right operand first. XOR acts on the packed word. -/
def eval {ι : Type*} : Term ι → (ι → Affine) → Affine
  | .var i, ρ => ρ i
  | .literal word, _ => word
  | .comp g f, ρ => FiniteAffine.comp (g.eval ρ) (f.eval ρ)
  | .xor g f, ρ => affineCode.symm (affineCode (g.eval ρ) ^^^ affineCode (f.eval ρ))

private theorem packed_scale (f : Affine) : (affineCode f).val / 64 = (cellCode f.scale).val := by
  change ((cellCode f.shift).val + 64 * (cellCode f.scale).val) / 64 = _
  have h := (cellCode f.shift).isLt
  omega

private theorem xor_scale_congr {g₁ g₂ f₁ f₂ : Affine}
    (hg : g₁.scale = g₂.scale) (hf : f₁.scale = f₂.scale) :
    (affineCode.symm (affineCode g₁ ^^^ affineCode f₁)).scale =
      (affineCode.symm (affineCode g₂ ^^^ affineCode f₂)).scale := by
  apply cellCode.injective
  apply Fin.ext
  rw [← packed_scale, ← packed_scale, affineCode.apply_symm_apply, affineCode.apply_symm_apply]
  rw [Fin.xor_val_of_two_pow (w := 12), Fin.xor_val_of_two_pow (w := 12)]
  rw [Nat.xor_div_two_pow (n := 6), Nat.xor_div_two_pow (n := 6)]
  rw [packed_scale, packed_scale, packed_scale, packed_scale, hg, hf]

/-- Equal input multipliers imply equal output multipliers for the same expression. -/
theorem scale_congr {ι : Type*} (t : Term ι) {ρ σ : ι → Affine}
    (h : ∀ i, (ρ i).scale = (σ i).scale) : (t.eval ρ).scale = (t.eval σ).scale := by
  induction t with
  | var i => exact h i
  | literal _ => rfl
  | comp g f hg hf =>
    change mulCell (g.eval ρ).scale (f.eval ρ).scale =
      mulCell (g.eval σ).scale (f.eval σ).scale
    rw [hg, hf]
  | xor _ _ hg hf => exact xor_scale_congr hg hf

/-- The ordinary inputs 0 and 21 cannot select output words 0 and 1344. -/
theorem no_reset_identity_selection (t : Term Unit) :
    ¬ (affineCode (t.eval (fun _ => constant (cellCode.symm 0))) = 0 ∧
      affineCode (t.eval (fun _ => constant (cellCode.symm 21))) = 1344) := by
  rintro ⟨h₀, h₂₁⟩
  have hs := t.scale_congr (ρ := fun _ => constant (cellCode.symm 0))
    (σ := fun _ => constant (cellCode.symm 21)) (fun _ => rfl)
  have hc := congrArg (fun s => (cellCode s).val) hs
  rw [← packed_scale, ← packed_scale, h₀, h₂₁] at hc
  exact (by decide : (0 : Fin 4096).val / 64 ≠ (1344 : Fin 4096).val / 64) hc

end Term

end D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
