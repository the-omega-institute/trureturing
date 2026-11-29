/- GID: D5/S3/Zeros/Hecke/MonodromyKernelFiltration
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/MonodromyKernelFiltration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graded monodromy kernels give a scaled Frobenius polynomial recursion. -/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Frobenius on primitive monodromy quotients, without an invariant splitting. -/

public section

namespace D5.S3.Zeros.Hecke.MonodromyKernelFiltration

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private def lower (N : Module.End k V) (r : ℕ) :
    Submodule k (LinearMap.ker (N ^ (r + 1))) :=
  (LinearMap.ker (N ^ r)).comap (LinearMap.ker (N ^ (r + 1))).subtype

/-- The successive quotient ker(N^(r+1))/ker(N^r), with r starting at zero. -/
abbrev gradedKernel (N : Module.End k V) (r : ℕ) :=
  (LinearMap.ker (N ^ (r + 1))) ⧸
    (LinearMap.ker (N ^ r)).comap (LinearMap.ker (N ^ (r + 1))).subtype

private theorem pow_covariance (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) (v : V) :
    (N ^ r) (B v) = (c : k) ^ r • B ((N ^ r) v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hv := congrArg (fun f : Module.End k V => f ((N ^ r) v)) h
    change N (B ((N ^ r) v)) = (c : k) • B (N ((N ^ r) v)) at hv
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv]
    simp [pow_succ', Module.End.mul_apply, smul_smul, mul_comm]

private theorem preserves_kernel (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    ∀ v ∈ LinearMap.ker (N ^ r), B v ∈ LinearMap.ker (N ^ r) := by
  intro v hv
  change (N ^ r) v = 0 at hv
  change (N ^ r) (B v) = 0
  rw [pow_covariance N B c h, hv, map_zero, smul_zero]

private theorem preserves_lower (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    lower N r ≤ (lower N r).comap (B.restrict (preserves_kernel N B c h (r + 1))) := by
  intro v hv
  exact preserves_kernel N B c h r v.val hv

/-- The endomorphism induced by B on the actual successive power-kernel quotient. -/
def gradedFrobenius (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) : Module.End k (gradedKernel N r) :=
  (lower N r).mapQ (lower N r)
    (B.restrict (preserves_kernel N B c h (r + 1))) (preserves_lower N B c h r)

private def kernelStep (N : Module.End k V) (r : ℕ) :
    LinearMap.ker (N ^ (r + 1 + 1)) →ₗ[k] LinearMap.ker (N ^ (r + 1)) :=
  (N.domRestrict (LinearMap.ker (N ^ (r + 1 + 1)))).codRestrict _ (by
    intro v
    change (N ^ (r + 1)) (N v.val) = 0
    rw [← Module.End.mul_apply, ← pow_succ]
    exact v.property)

private theorem step_lower (N : Module.End k V) (r : ℕ) :
    lower N (r + 1) ≤ (lower N r).comap (kernelStep N r) := by
  intro v hv
  change (N ^ r) (N v.val) = 0
  rw [← Module.End.mul_apply, ← pow_succ]
  exact hv

/-- The canonical map [v] to [Nv] between adjacent graded power kernels. -/
def lowering (N : Module.End k V) (r : ℕ) :
    gradedKernel N (r + 1) →ₗ[k] gradedKernel N r :=
  (lower N (r + 1)).mapQ (lower N r) (kernelStep N r) (step_lower N r)

private theorem lowering_injective (N : Module.End k V) (r : ℕ) :
    Function.Injective (lowering N r) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change Submodule.Quotient.mk (kernelStep N r v) = 0 at hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hv := (Submodule.Quotient.mk_eq_zero _).mp hx
    change (N ^ (r + 1)) v.val = 0
    change (N ^ r) (N v.val) = 0 at hv
    simpa only [pow_succ, Module.End.mul_apply] using hv

private theorem graded_covariance (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    (gradedFrobenius N B c h r).comp (lowering N r) =
      (lowering N r).comp ((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H v =>
      have hv := congrArg (fun f : Module.End k V => f v.val) h
      change N (B v.val) = (c : k) • B (N v.val) at hv
      have hv' : B (N v.val) = (↑c⁻¹ : k) • N (B v.val) := by
        rw [hv, smul_smul]
        simp
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
      change Submodule.Quotient.mk
          ((B.restrict (preserves_kernel N B c h (r + 1))) (kernelStep N r v)) =
        Submodule.Quotient.mk ((↑c⁻¹ : k) •
          kernelStep N r ((B.restrict (preserves_kernel N B c h (r + 1 + 1))) v))
      congr 1
      apply Subtype.ext
      exact hv'

private theorem preserves_range (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    ∀ x ∈ (lowering N r).range,
      gradedFrobenius N B c h r x ∈ (lowering N r).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨(↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1) v, ?_⟩
  exact (LinearMap.congr_fun (graded_covariance N B c h r) v).symm

/-- The primitive quotient action on G_r/range([v] to [Nv]). -/
def primitiveFrobenius (N B : Module.End k V) (c : kˣ)
    (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    Module.End k (gradedKernel N r ⧸ (lowering N r).range) :=
  (lowering N r).range.mapQ (lowering N r).range
    (gradedFrobenius N B c h r) (preserves_range N B c h r)

private theorem charpoly_restrict_quotient
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (S : Submodule k V)
    (hf : ∀ x ∈ S, f x ∈ S) :
    f.charpoly = (f.restrict hf).charpoly * (S.mapQ S f hf).charpoly := by
  classical
  let bS := Module.finBasis k S
  let bQ := Module.finBasis k (V ⧸ S)
  let b := bS.sumQuot bQ
  let A := LinearMap.toMatrix b b f
  let U : Matrix (Fin (Module.finrank k S)) (Fin (Module.finrank k (V ⧸ S))) k :=
    fun i j => A (Sum.inl i) (Sum.inr j)
  have hA : A = Matrix.fromBlocks
      (LinearMap.toMatrix bS bS (f.restrict hf)) U 0
      (LinearMap.toMatrix bQ bQ (S.mapQ S f hf)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [A, b, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
          Module.Basis.sumQuot_inl]
        change (bS.sumQuot bQ).repr (f (bS j)) (Sum.inl i) =
          bS.repr (f.restrict hf (bS j)) i
        exact Module.Basis.sumQuot_repr_inl bS bQ (f.restrict hf (bS j)) i
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        simp only [A, b, Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply,
          Module.Basis.sumQuot_inl, Matrix.zero_apply]
        change (bS.sumQuot bQ).repr (f (bS j)) (Sum.inr i) = 0
        exact Module.Basis.sumQuot_repr_inr_of_mem bS bQ _ (hf _ (bS j).property) i
      | inr j =>
        simp only [A, b, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
        change (bS.sumQuot bQ).repr (f ((bS.sumQuot bQ) (Sum.inr j))) (Sum.inr i) =
          bQ.repr ((S.mapQ S f hf) (bQ j)) i
        rw [Module.Basis.sumQuot_repr_inr]
        rw [← Module.Basis.sumQuot_inr bS bQ j]
        rfl
  calc
    f.charpoly = A.charpoly := (LinearMap.charpoly_toMatrix f b).symm
    _ = _ := by
      rw [hA, Matrix.charpoly_fromBlocks_zero₂₁,
        LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]


/-- Adjacent graded kernels inject with inverse-scalar covariance and give the primitive
Frobenius characteristic-polynomial recursion. -/
theorem graded_charpoly_recursion [FiniteDimensional k V]
    (N B : Module.End k V) (c : kˣ) (h : N * B = (c : k) • (B * N)) (r : ℕ) :
    Function.Injective (lowering N r) ∧
    (gradedFrobenius N B c h r).comp (lowering N r) =
      (lowering N r).comp ((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)) ∧
    (gradedFrobenius N B c h r).charpoly =
      ((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)).charpoly *
        (primitiveFrobenius N B c h r).charpoly := by
  refine ⟨lowering_injective N r, graded_covariance N B c h r, ?_⟩
  let e := LinearEquiv.ofInjective (lowering N r) (lowering_injective N r)
  have he : e.conj ((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)) =
      (gradedFrobenius N B c h r).restrict (preserves_range N B c h r) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hc := LinearMap.congr_fun (graded_covariance N B c h r) (e.symm x)
    have hex : lowering N r (e.symm x) = x.val :=
      congrArg Subtype.val (e.apply_symm_apply x)
    change lowering N r (((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)) (e.symm x)) =
      gradedFrobenius N B c h r x.val
    simpa only [LinearMap.comp_apply, hex] using hc.symm
  rw [charpoly_restrict_quotient (gradedFrobenius N B c h r)
    (lowering N r).range (preserves_range N B c h r), ← he, e.charpoly_conj]
  rfl

end
end D5.S3.Zeros.Hecke.MonodromyKernelFiltration
