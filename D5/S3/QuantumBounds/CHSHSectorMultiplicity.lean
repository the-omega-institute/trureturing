/- GID: D5/S3/QuantumBounds/CHSHSectorMultiplicity
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/CHSHSectorMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine finite CHSH spectral multiplicities from the commutator sectors. -/

import D5.S3.QuantumBounds.LandauIdentity

/-! Exact dimensions of the finite CHSH and commutator eigenspaces. -/

namespace D5.S3.QuantumBounds.CHSHSectorMultiplicity

open Matrix Module.End
open scoped Kronecker

noncomputable section

variable {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype ι] [DecidableEq ι]

/-- The four-term CHSH matrix. -/
def chsh (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁

private def commutator (A₀ A₁ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A₀ * A₁ - A₁ * A₀

/-- The negative tensor product of the two local commutators. -/
def area (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  -(commutator A₀ A₁ ⊗ₖ commutator B₀ B₁)

private abbrev endOf (M : Matrix ι ι ℂ) := M.toLinAlgEquiv'

/-- The complex eigenspace of a square matrix acting by multiplication on columns. -/
abbrev sector (M : Matrix ι ι ℂ) (s : ℂ) := eigenspace M.toLin' s

private theorem local_anticommute (X Y : Matrix ι ι ℂ) (hX : X ^ 2 = 1) :
    X * commutator X Y = -(commutator X Y * X) ∧
    X * commutator Y X = -(commutator Y X * X) := by
  simp only [commutator, mul_sub, sub_mul, ← mul_assoc, ← pow_two, hX, one_mul]
  have h : X * Y * X - Y * X * X = X * Y * X - Y := by
    rw [mul_assoc Y, ← pow_two, hX, mul_one]
  rw [h]
  have h' : Y * X * X - X * Y * X = Y - X * Y * X := by
    rw [mul_assoc Y, ← pow_two, hX, mul_one]
  rw [h']
  constructor <;> abel

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem kron_neg_left (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by ext; simp

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem kron_neg_right (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by ext; simp

section Observables

variable (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
  (hA₀ : A₀.IsHermitian ∧ A₀ ^ 2 = 1) (hA₁ : A₁.IsHermitian ∧ A₁ ^ 2 = 1)
  (hB₀ : B₀.IsHermitian ∧ B₀ ^ 2 = 1) (hB₁ : B₁.IsHermitian ∧ B₁ ^ 2 = 1)

local notation "S" => chsh A₀ A₁ B₀ B₁
local notation "C" => area A₀ A₁ B₀ B₁
local notation "P" => commutator A₀ A₁ ⊗ₖ (1 : Matrix n n ℂ)
local notation "Q" => (1 : Matrix m m ℂ) ⊗ₖ commutator B₀ B₁
local notation "T" => A₀ ⊗ₖ (1 : Matrix n n ℂ)

include hA₀ hA₁ in
private theorem left_anticommute : S * P = -(P * S) := by
  simp only [chsh, sub_mul, add_mul, mul_sub, mul_add, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, (local_anticommute A₀ A₁ hA₀.2).1,
    (local_anticommute A₁ A₀ hA₁.2).2, kron_neg_left]
  abel

include hB₀ hB₁ in
private theorem right_anticommute : S * Q = -(Q * S) := by
  simp only [chsh, sub_mul, add_mul, mul_sub, mul_add, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, (local_anticommute B₀ B₁ hB₀.2).1,
    (local_anticommute B₁ B₀ hB₁.2).2, kron_neg_right]
  abel

private theorem lifted_products : P * Q = -C ∧ Q * P = -C := by
  simp [area, ← Matrix.mul_kronecker_mul]

include hA₀ in
private theorem area_flip_algebra : C * T = -(T * C) ∧ T * T = 1 := by
  constructor
  · simp [area, ← Matrix.mul_kronecker_mul, (local_anticommute A₀ A₁ hA₀.2).1,
      kron_neg_left]
  · rw [← Matrix.mul_kronecker_mul, ← pow_two, hA₀.2, one_mul, Matrix.one_kronecker_one]

include hA₀ hA₁ hB₀ hB₁ in
private theorem square_end : endOf S * endOf S = (4 : ℂ) • 1 + endOf C := by
  have h := congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M)
    (LandauIdentity.landau_identity A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁)
  change endOf (S ^ 2) = endOf (4 • (1 : Matrix (m × n) (m × n) ℂ) + C) at h
  simp only [pow_two, map_mul, map_add, map_nsmul, map_one] at h
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  exact h

include hA₀ hA₁ hB₀ hB₁ in
private theorem chsh_hermitian : (S).IsHermitian := by
  change Sᴴ = S
  simp [chsh, Matrix.conjTranspose_kronecker, hA₀.1.eq, hA₁.1.eq, hB₀.1.eq, hB₁.1.eq]

end Observables

omit [Fintype ι] [DecidableEq ι] in
private theorem flip_mem {F G : Module.End ℂ (ι → ℂ)} (h : F * G = -(G * F))
    {s : ℂ} {v : ι → ℂ} (hv : v ∈ eigenspace F s) :
    G v ∈ eigenspace F (-s) := by
  rw [mem_eigenspace_iff] at hv ⊢
  have hv' := congrArg (fun E : Module.End ℂ (ι → ℂ) => E v) h
  simpa [hv] using hv'

private def flipEquiv {F G H : Module.End ℂ (ι → ℂ)} {s : ℂ}
    (hG : F * G = -(G * F)) (hH : F * H = -(H * F))
    (hHG : ∀ v ∈ eigenspace F s, H (G v) = v)
    (hGH : ∀ v ∈ eigenspace F (-s), G (H v) = v) :
    eigenspace F s ≃ₗ[ℂ] eigenspace F (-s) :=
  LinearEquiv.ofLinearMap
    (G.domRestrict _ |>.codRestrict _ fun v => flip_mem hG v.2)
    (H.domRestrict _ |>.codRestrict _ fun v => by simpa using flip_mem hH v.2)
    (by ext v; exact congrFun (hGH v.1 v.2) _)
    (by ext v; exact congrFun (hHG v.1 v.2) _)

omit [Fintype ι] [DecidableEq ι] in
private theorem area_of_chsh {F G : Module.End ℂ (ι → ℂ)}
    (h : F * F = (4 : ℂ) • 1 + G) {s : ℂ} {v : ι → ℂ}
    (hv : v ∈ eigenspace F s) : v ∈ eigenspace G (s ^ 2 - 4) := by
  rw [mem_eigenspace_iff] at hv ⊢
  have h' := congrArg (fun E : Module.End ℂ (ι → ℂ) => E v) h
  change F (F v) = (4 : ℂ) • v + G v at h'
  rw [hv, map_smul, hv, smul_smul, ← pow_two] at h'
  rw [sub_smul, h', add_sub_cancel_left]

section Multiplicity

variable (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
  (hA₀ : A₀.IsHermitian ∧ A₀ ^ 2 = 1) (hA₁ : A₁.IsHermitian ∧ A₁ ^ 2 = 1)
  (hB₀ : B₀.IsHermitian ∧ B₀ ^ 2 = 1) (hB₁ : B₁.IsHermitian ∧ B₁ ^ 2 = 1)

local notation "S" => chsh A₀ A₁ B₀ B₁
local notation "C" => area A₀ A₁ B₀ B₁
local notation "P" => commutator A₀ A₁ ⊗ₖ (1 : Matrix n n ℂ)
local notation "Q" => (1 : Matrix m m ℂ) ⊗ₖ commutator B₀ B₁

/-- Multiplication by the lifted left commutator exchanges opposite CHSH sectors.
Its inverse is the lifted right commutator scaled by `-(s² - 4)⁻¹`. -/
def chshSignEquiv (s : ℂ) (hs : s ^ 2 ≠ 4) : sector S s ≃ₗ[ℂ] sector S (-s) := by
  let c := s ^ 2 - 4
  have hc : c ≠ 0 := sub_ne_zero.mpr hs
  have hP : endOf S * endOf P = -(endOf P * endOf S) := by
    simpa using congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M)
      (left_anticommute A₀ A₁ B₀ B₁ hA₀ hA₁)
  have hQ : endOf S * endOf Q = -(endOf Q * endOf S) := by
    simpa using congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M)
      (right_anticommute A₀ A₁ B₀ B₁ hB₀ hB₁)
  have inverse {U V : Matrix (m × n) (m × n) ℂ} (hUV : U * V = -C)
      {v : (m × n) → ℂ} (hv : v ∈ sector C c) : (-c⁻¹) • endOf U (endOf V v) = v := by
    have h := congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M v) hUV
    have h' : endOf U (endOf V v) = -(endOf C v) := by
      simpa only [map_mul, Module.End.mul_apply, map_neg, LinearMap.neg_apply] using h
    have hv' : endOf C v = c • v := mem_eigenspace_iff.mp hv
    rw [h', hv', smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc,
      neg_smul, one_smul, neg_neg]
  refine flipEquiv (H := (-c⁻¹) • endOf Q) hP ?_ ?_ ?_
  · change endOf S * ((-c⁻¹) • endOf Q) = -(((-c⁻¹) • endOf Q) * endOf S)
    rw [mul_smul_comm, smul_mul_assoc, hQ, smul_neg]
  · intro v hv
    exact inverse (lifted_products A₀ A₁ B₀ B₁).2
      (area_of_chsh (square_end A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁) hv)
  · intro v hv
    rw [LinearMap.smul_apply, map_smul]
    apply inverse (lifted_products A₀ A₁ B₀ B₁).1
    simpa [c] using area_of_chsh (square_end A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁) hv

/-- Multiplication by the lifted first observable exchanges opposite commutator sectors. -/
def areaSignEquiv (c : ℂ) : sector C c ≃ₗ[ℂ] sector C (-c) := by
  let T := A₀ ⊗ₖ (1 : Matrix n n ℂ)
  obtain ⟨h, hT⟩ := area_flip_algebra A₀ A₁ B₀ B₁ hA₀
  have hf : endOf C * endOf T = -(endOf T * endOf C) := by
    simpa using congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M) h
  have hinv (v : (m × n) → ℂ) : endOf T (endOf T v) = v := by
    simpa using congrArg (fun M : Matrix (m × n) (m × n) ℂ => endOf M v) hT
  exact flipEquiv hf hf (fun v _ => hinv v) (fun v _ => hinv v)

open scoped ComplexOrder in
include hA₀ hA₁ hB₀ hB₁ in
/-- The lower endpoint of the commutator spectrum is exactly the CHSH kernel. -/
theorem lowerEndpoint : sector C (-4) = LinearMap.ker (S).toLin' := by
  have h := square_end A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  have hS := chsh_hermitian A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  ext v
  rw [mem_eigenspace_iff, LinearMap.mem_ker]
  have h' := congrArg (fun E : Module.End ℂ ((m × n) → ℂ) => E v) h
  change endOf S (endOf S v) = (4 : ℂ) • v + endOf C v at h'
  have hz : endOf S (endOf S v) = 0 ↔ endOf S v = 0 := by
    simpa only [Matrix.toLinAlgEquiv'_apply, hS.eq, Matrix.mulVec_mulVec] using
      Matrix.conjTranspose_mul_self_mulVec_eq_zero S v
  change endOf C v = (-4 : ℂ) • v ↔ endOf S v = 0
  rw [← hz, h', add_eq_zero_iff_eq_neg', neg_smul]

include hA₀ hA₁ hB₀ hB₁ in
private theorem splitting (r : ℂ) (hr : r ≠ 0) :
    sector S r ⊔ sector S (-r) = sector C (r ^ 2 - 4) := by
  let F := endOf S
  let G := endOf C
  have h := square_end A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  change eigenspace F r ⊔ eigenspace F (-r) = eigenspace G (r ^ 2 - 4)
  apply le_antisymm
  · refine sup_le (fun v hv => area_of_chsh h hv) (fun v hv => ?_)
    simpa only [neg_sq] using area_of_chsh h hv
  · intro v hv
    rw [mem_eigenspace_iff] at hv
    have hsq := congrArg (fun E : Module.End ℂ ((m × n) → ℂ) => E v) h
    change F (F v) = (4 : ℂ) • v + G v at hsq
    rw [hv, ← add_smul, add_sub_cancel] at hsq
    have hscale : r⁻¹ • F (F v) = r • v := by
      rw [hsq, smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    have hscale' : r • (r⁻¹ • F v) = F v := by
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    let a := (2 : ℂ)⁻¹ • (v + r⁻¹ • F v)
    let b := (2 : ℂ)⁻¹ • (v - r⁻¹ • F v)
    refine Submodule.mem_sup.mpr ⟨a, mem_eigenspace_iff.mpr ?_, b,
      mem_eigenspace_iff.mpr ?_, ?_⟩
    · dsimp only [a]
      simp only [map_smul, map_add, hscale]
      rw [smul_comm r, smul_add r, hscale', add_comm (F v)]
    · dsimp only [b]
      simp only [map_smul, map_sub, hscale]
      rw [smul_comm (-r), neg_smul, smul_sub r, hscale', neg_sub]
    · dsimp only [a, b]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

include hA₀ hA₁ hB₀ hB₁ in
/-- Each nonzero root and its negative exhaust their common commutator sector. -/
theorem sectorDimension (r : ℂ) (hr : r ≠ 0) :
    Module.finrank ℂ (sector C (r ^ 2 - 4)) =
      Module.finrank ℂ (sector S r) + Module.finrank ℂ (sector S (-r)) := by
  have hne : r ≠ -r := by
    intro h
    apply hr
    linear_combination (1 / 2 : ℂ) * h
  have hd := (eigenspaces_iSupIndep (S).toLin').pairwiseDisjoint hne
  rw [← splitting A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ r hr,
    ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

include hA₀ hA₁ hB₀ hB₁ in
/-- Away from the zero commutator sector, the two distinct roots have equal dimension. -/
theorem balancedSectorDimension (r : ℂ) (hr : r ≠ 0) (hr₄ : r ^ 2 ≠ 4) :
    Module.finrank ℂ (sector C (r ^ 2 - 4)) = 2 * Module.finrank ℂ (sector S r) := by
  rw [sectorDimension A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ r hr,
    ← (chshSignEquiv A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ r hr₄).finrank_eq, two_mul]

end Multiplicity

end

end D5.S3.QuantumBounds.CHSHSectorMultiplicity
