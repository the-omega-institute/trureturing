/- GID: D5/S3/Zeros/Hecke/MonodromyHomKernel
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/MonodromyHomKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic monodromy Hom Frobenius polynomials reduce to a power kernel. -/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Pi
public import Lean.Elab.Tactic.Omega

/-! Terminal-column reconstruction of actual cyclic monodromy Hom kernels. -/

public section

namespace D5.S3.Zeros.Hecke.MonodromyHomKernel

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private abbrev basis (n : ℕ) := Pi.basisFun k (Fin (n + 1))

/-- The lowering Jordan block of length n+1, in the standard basis. -/
def jordan (n : ℕ) : Module.End k (Fin (n + 1) → k) :=
  (basis n).constr k (Fin.cases 0 fun i : Fin n => basis n i.castSucc)

private theorem jordan_zero (n : ℕ) : jordan (k := k) n (basis n 0) = 0 := by
  simp [jordan]

private theorem jordan_succ (n : ℕ) (i : Fin n) :
    jordan (k := k) n (basis n i.succ) = basis n i.castSucc := by
  simp [jordan]

/-- The actual commutator kernel N X - X N_source = 0. -/
def homKernel (N : Module.End k V) (n : ℕ) :
    Submodule k ((Fin (n + 1) → k) →ₗ[k] V) where
  carrier := {X | N.comp X = X.comp (jordan n)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq, LinearMap.comp_add, LinearMap.add_comp]
    rw [hX, hY]
  smul_mem' := by
    intro s X hX
    simp only [Set.mem_ofPred_eq, LinearMap.comp_smul, LinearMap.smul_comp]
    rw [hX]

private theorem column_reconstruction (N : Module.End k V) (n : ℕ)
    (X : homKernel N n) (j : Fin (n + 1)) :
    (X : (Fin (n + 1) → k) →ₗ[k] V) (basis n j) =
      (N ^ (n - j.val)) ((X : (Fin (n + 1) → k) →ₗ[k] V) (basis n (Fin.last n))) := by
  induction j using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
    have h := congrArg (fun f => f (basis n i.succ)) X.property
    simp only [LinearMap.comp_apply, jordan_succ] at h
    rw [← h, ih]
    have he : n - (i.castSucc : Fin (n + 1)).val =
        (n - (i.succ : Fin (n + 1)).val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, pow_succ']
    rfl

private theorem terminal_mem (N : Module.End k V) (n : ℕ) (X : homKernel N n) :
    (X : (Fin (n + 1) → k) →ₗ[k] V) (basis n (Fin.last n)) ∈
      LinearMap.ker (N ^ (n + 1)) := by
  have h := congrArg (fun f => f (basis n 0)) X.property
  simp only [LinearMap.comp_apply, jordan_zero, map_zero] at h
  rw [column_reconstruction N n X 0] at h
  simpa only [Fin.val_zero, Nat.sub_zero, pow_succ', Module.End.mul_apply,
    LinearMap.mem_ker] using h

private def reconstruct (N : Module.End k V) (n : ℕ)
    (v : LinearMap.ker (N ^ (n + 1))) : homKernel N n :=
  ⟨(basis n).constr k (fun j => (N ^ (n - j.val)) (v : V)), by
    apply (basis n).ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [LinearMap.comp_apply, Module.Basis.constr_basis, jordan_zero, map_zero,
        Fin.val_zero, Nat.sub_zero]
      have h : (N ^ (n + 1)) (v : V) = 0 := v.property
      simpa only [pow_succ', Module.End.mul_apply] using h
    · simp only [LinearMap.comp_apply, Module.Basis.constr_basis, jordan_succ]
      have he : n - (i.castSucc : Fin (n + 1)).val =
          (n - (i.succ : Fin (n + 1)).val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [he]
      exact (congrArg (fun T : Module.End k V => T (v : V))
        (pow_succ' N (n - i.succ.val))).symm⟩

/-- Evaluation at the final source basis vector reconstructs every intertwiner. -/
def terminalEquiv (N : Module.End k V) (n : ℕ) :
    homKernel N n ≃ₗ[k] LinearMap.ker (N ^ (n + 1)) where
  toFun X := ⟨(X : (Fin (n + 1) → k) →ₗ[k] V) (basis n (Fin.last n)),
    terminal_mem N n X⟩
  invFun := reconstruct N n
  left_inv X := by
    apply Subtype.ext
    apply (basis n).ext
    intro j
    simpa only [reconstruct, Module.Basis.constr_basis] using
      (column_reconstruction N n X j).symm
  right_inv v := by
    apply Subtype.ext
    simp [reconstruct]
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- A diagonal Frobenius with initial eigenvalue alpha and consecutive ratio c. -/
def sourceFrobenius (α c : kˣ) (n : ℕ) :
    (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k) :=
  LinearEquiv.ofLinearMap
    ((basis n).constr k fun j => ((α * c ^ j.val : kˣ) : k) • basis n j)
    ((basis n).constr k fun j => (((α * c ^ j.val)⁻¹ : kˣ) : k) • basis n j)
    (by
      apply (basis n).ext
      intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul,
        LinearMap.id_apply, smul_smul]
      simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (by
      apply (basis n).ext
      intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul,
        LinearMap.id_apply, smul_smul]
      simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])

private theorem source_inverse_basis (α c : kˣ) (n : ℕ) (j : Fin (n + 1)) :
    (sourceFrobenius α c n).symm.toLinearMap (basis n j) =
      (((α * c ^ j.val)⁻¹ : kˣ) : k) • basis n j := by
  exact (basis n).constr_basis k _ j

private theorem power_covariance (N B : Module.End k V) (c : kˣ)
    (h : N.comp B = (c : k) • (B.comp N)) (m : ℕ) (v : V) :
    (N ^ m) (B v) = (c : k) ^ m • B ((N ^ m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv := congrArg (fun f => f ((N ^ m) v)) h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
    simp only [pow_succ', Module.End.mul_apply]
    rw [ih, map_smul, hv, smul_smul]
    simp only [mul_comm]

private theorem frobenius_preserves (N B : Module.End k V) (α c : kˣ)
    (h : N.comp B = (c : k) • (B.comp N)) (n : ℕ) (X : homKernel N n) :
    B.comp ((X : (Fin (n + 1) → k) →ₗ[k] V).comp
      (sourceFrobenius α c n).symm.toLinearMap) ∈ homKernel N n := by
  apply (basis n).ext
  intro j
  have hX (j : Fin (n + 1)) := congrArg (fun f => f (basis n j)) X.property
  have hB (v : V) := congrArg (fun f => f v) h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hX hB
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [LinearMap.comp_apply, source_inverse_basis, map_smul, jordan_zero,
      map_zero]
    rw [hB, hX, jordan_zero]
    simp only [map_zero, smul_zero]
  · simp only [LinearMap.comp_apply, source_inverse_basis, map_smul, jordan_succ]
    rw [hB, hX, jordan_succ, smul_smul]
    congr 1
    change ((((α * c ^ (i.val + 1))⁻¹ * c : kˣ) : k)) =
      (((α * c ^ i.val)⁻¹ : kˣ) : k)
    apply congrArg (fun z : kˣ => (z : k))
    calc
      (α * c ^ (i.val + 1))⁻¹ * c =
          (c * c⁻¹) * (α⁻¹ * (c ^ i.val)⁻¹) := by
        simp only [pow_succ, mul_inv_rev]
        ac_rfl
      _ = (α * c ^ i.val)⁻¹ := by simp [mul_inv_rev, mul_comm]

/-- Actual Frobenius on the monodromy Hom kernel is target action and inverse source action. -/
def homFrobenius (N B : Module.End k V) (α c : kˣ)
    (h : N.comp B = (c : k) • (B.comp N)) (n : ℕ) :
    Module.End k (homKernel N n) where
  toFun X := ⟨B.comp ((X : (Fin (n + 1) → k) →ₗ[k] V).comp
    (sourceFrobenius α c n).symm.toLinearMap), frobenius_preserves N B α c h n X⟩
  map_add' X Y := by
    apply Subtype.ext
    simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' s X := by
    apply Subtype.ext
    simp [LinearMap.smul_comp, LinearMap.comp_smul]

/-- The transported Frobenius is the target operator restricted to ker(N^(n+1)),
multiplied by the inverse of the final source eigenvalue. -/
@[expose] def kernelFrobenius (N B : Module.End k V) (α c : kˣ)
    (h : N.comp B = (c : k) • (B.comp N)) (n : ℕ) :
    Module.End k (LinearMap.ker (N ^ (n + 1))) :=
  (((α * c ^ n)⁻¹ : kˣ) : k) • B.restrict (fun v hv => by
    change (N ^ (n + 1)) (B v) = 0
    rw [power_covariance N B c h, show (N ^ (n + 1)) v = 0 from hv,
      map_zero, smul_zero])

/-- Terminal evaluation conjugates actual Hom Frobenius to the scaled power-kernel
operator and preserves its characteristic polynomial. -/
theorem hom_frobenius_transport
    (N B : Module.End k V) (α c : kˣ)
    (h : N.comp B = (c : k) • (B.comp N)) (n : ℕ) :
    (terminalEquiv N n).conj (homFrobenius N B α c h n) =
        kernelFrobenius N B α c h n ∧
      ∀ [FiniteDimensional k V], (homFrobenius N B α c h n).charpoly =
      (kernelFrobenius N B α c h n).charpoly := by
  let e := terminalEquiv N n
  have he : e.conj (homFrobenius N B α c h n) = kernelFrobenius N B α c h n := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change B (((e.symm v : homKernel N n) : (Fin (n + 1) → k) →ₗ[k] V)
      ((sourceFrobenius α c n).symm.toLinearMap (basis n (Fin.last n)))) =
      (((α * c ^ n)⁻¹ : kˣ) : k) • B (v : V)
    rw [source_inverse_basis, map_smul, map_smul]
    change _ • B ((e (e.symm v) : LinearMap.ker (N ^ (n + 1))) : V) = _
    rw [e.apply_symm_apply]
    simp only [Fin.val_last]
  refine ⟨he, ?_⟩
  intro inst
  rw [← he, e.charpoly_conj]

end

end D5.S3.Zeros.Hecke.MonodromyHomKernel
