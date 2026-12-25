/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Sums of affine constants and translations agree in the matrix image, and two affine outputs with a common third coordinate have a nonfactorable two-axis slice. -/

import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix FiniteAffine

private theorem eval_translation_equiv (x : Cell) :
    ∃ e : Cell ≃ Cell, ∀ b, eval ⟨(1,1,1), b⟩ x = e b := by
  have step (a b : Fin 4) :
      fieldAdd (fieldMul 1 a) (fieldAdd (fieldMul 1 a) b) = b := by
    revert a b
    decide +kernel
  let g : Cell → Cell := fun b => eval ⟨(1,1,1), b⟩ x
  have hg (b : Cell) : g (g b) = b := by
    simp only [g, eval, mulCell, addCell, step]
  exact ⟨⟨g, g, hg, hg⟩, fun _ => rfl⟩

/-- Distinct formal sums of all constants and all translations have the same image. -/
theorem constants_translations_coefficient_collision (K : Type*) [Field K] [CharZero K] :
    let constants : Cell × Cell → K := fun p => if p.1 = (0,0,0) then 1 else 0
    let translations : Cell × Cell → K := fun p => if p.1 = (1,1,1) then 1 else 0
    constants ≠ translations ∧
      affineCoefficients K constants = Matrix.of (fun _ _ => 1) ∧
      affineCoefficients K translations = Matrix.of (fun _ _ => 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h ((0,0,0), (0,0,0))
    simp at hh
  · funext y x
    simp only [affineCoefficients, Fintype.linearCombination_apply, Matrix.sum_apply,
      Algebra.smul_def,
      AlgHom.mapMatrix_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0,0,0)]
    · simp only [ite_true]
      have hEntry (b : Cell) : forwardAffine (0,0,0) b y x = if y = b then 1 else 0 := by
        change (if y = eval (constant b) x then 1 else 0) = _
        have hComp := (left_zero_iff (constant b)).mpr ⟨b, rfl⟩ (constant x)
        have hConstant : eval (constant b) x = b :=
          congrArg Affine.shift ((comp_constant (constant b) x).symm.trans hComp)
        rw [hConstant]
      simp [hEntry]
    · intro a _ ha
      simp [ha]
    · simp
  · funext y x
    obtain ⟨p, hp⟩ := eval_translation_equiv x
    simp only [affineCoefficients, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul,
      AlgHom.mapMatrix_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (1,1,1)]
    · simp only [ite_true, one_mul]
      have hentry (b : Cell) :
          (↑(forwardAffine (1,1,1) b y x) : K) = if b = p.symm y then 1 else 0 := by
        rw [show forwardAffine (1,1,1) b y x =
          (if y = eval ⟨(1,1,1), b⟩ x then 1 else 0) from rfl, hp]
        have he : y = p b ↔ b = p.symm y := by
          constructor
          · intro e
            exact p.injective (e.symm.trans (p.apply_symm_apply y).symm)
          · intro e
            rw [e, p.apply_symm_apply]
        by_cases hb : b = p.symm y
        · rw [ite_eq_left (he.mpr hb), ite_eq_left hb, Rat.cast_one]
        · have hn : y ≠ p b := fun hy => hb (he.mp hy)
          rw [ite_eq_right hn, ite_eq_right hb, Rat.cast_zero]
      trans ∑ b : Cell, (if b = p.symm y then (1 : K) else 0)
      · apply Finset.sum_congr rfl
        intro b _
        exact hentry b
      · simp
    · intro a _ ha
      simp [ha]
    · simp

/-- On the common third-coordinate slice, two affine outputs that differ on both
remaining axes give a non-product amplitude whenever both coefficients are nonzero. -/
theorem affine_superposition_slice_nonfactorization
    (f g : Affine) (x : Cell) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hfirst : (eval f x).1 ≠ (eval g x).1)
    (hsecond : (eval f x).2.1 ≠ (eval g x).2.1)
    (hthird : (eval f x).2.2 = (eval g x).2.2) :
    let amp : Cell → ℂ := fun y =>
      α * (forwardAffine f.scale f.shift y x : ℂ) +
        β * (forwardAffine g.scale g.shift y x : ℂ)
    ¬ ∃ u v : Fin 4 → ℂ, ∀ a b, amp (a, b, (eval f x).2.2) = u a * v b := by
  have entry (m : Affine) (y : Cell) :
      (forwardAffine m.scale m.shift y x : ℂ) = if y = eval m x then 1 else 0 := by
    change (↑(if y = eval m x then (1 : ℚ) else 0) : ℂ) = _
    split <;> simp
  rcases hp : eval f x with ⟨a₀, b₀, c₀⟩
  rcases hq : eval g x with ⟨a₁, b₁, c₁⟩
  simp only [hp, hq] at hfirst hsecond hthird
  subst c₁
  dsimp only
  rintro ⟨u, v, factor⟩
  simp only [entry, hp, hq] at factor
  have h00 : α = u a₀ * v b₀ := by
    simpa [hfirst, hsecond] using factor a₀ b₀
  have h11 : β = u a₁ * v b₁ := by
    simpa [Ne.symm hfirst, Ne.symm hsecond] using factor a₁ b₁
  have h01 : 0 = u a₀ * v b₁ := by
    simpa [hfirst, Ne.symm hsecond] using factor a₀ b₁
  have h10 : 0 = u a₁ * v b₀ := by
    simpa [Ne.symm hfirst, hsecond] using factor a₁ b₀
  apply mul_ne_zero hα hβ
  calc
    α * β = (u a₀ * v b₁) * (u a₁ * v b₀) := by rw [h00, h11]; ring
    _ = 0 := by rw [← h01, ← h10, zero_mul]

end D5.S3.Quantum.Algebra.AffineWalsh
