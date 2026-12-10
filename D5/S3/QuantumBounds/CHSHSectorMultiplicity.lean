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

private theorem mem_realSpectrum_iff (M : Matrix ι ι ℂ) (s : ℝ) :
    s ∈ spectrum ℝ M ↔ 0 < Module.finrank ℂ (sector M (s : ℂ)) := by
  rw [← spectrum.algebraMap_mem_iff ℂ, ← Matrix.spectrum_toLin',
    ← hasEigenvalue_iff_mem_spectrum, hasEigenvalue_iff, Nat.pos_iff_ne_zero]
  have hz : Module.finrank ℂ (sector M (s : ℂ)) = 0 ↔ sector M (s : ℂ) = ⊥ :=
    Submodule.finrank_eq_zero
  exact hz.not.symm

include hA₀ hA₁ hB₀ hB₁ in
private theorem mem_area_spectrum (c : ℝ) :
    c ∈ spectrum ℝ C ↔ ∃ s ∈ spectrum ℝ S, s ^ 2 = 4 + c := by
  have hs := chsh_hermitian A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  have h := LandauIdentity.landau_identity A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  change S ^ 2 = 4 • (1 : Matrix (m × n) (m × n) ℂ) + C at h
  rw [← spectrum.algebraMap_mem_iff ℂ]
  change (c : ℂ) ∈ spectrum ℂ C ↔ _
  rw [← spectrum.add_mem_add_iff (a := C) (r := (c : ℂ)) (s := 4)]
  have hFour : algebraMap ℂ (Matrix (m × n) (m × n) ℂ) 4 = 4 •
      (1 : Matrix (m × n) (m × n) ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  rw [hFour, ← h, spectrum.map_pow_of_pos S (by decide : 0 < 2),
    hs.spectrum_eq_image_range, hs.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩
    refine ⟨hs.eigenvalues i, ⟨i, rfl⟩, ?_⟩
    change (↑(hs.eigenvalues i) : ℂ) ^ 2 = ↑c + 4 at hi
    exact_mod_cast (hi.trans (add_comm _ _))
  · rintro ⟨s, ⟨i, rfl⟩, hi⟩
    refine ⟨↑(hs.eigenvalues i), ⟨_, ⟨i, rfl⟩, rfl⟩, ?_⟩
    change (↑(hs.eigenvalues i) : ℂ) ^ 2 = ↑c + 4
    exact_mod_cast (hi.trans (add_comm _ _))

include hA₀ in
private theorem area_spectrum_neg {c : ℝ} (hc : c ∈ spectrum ℝ C) : -c ∈ spectrum ℝ C := by
  rw [mem_realSpectrum_iff, Complex.ofReal_neg]
  rw [mem_realSpectrum_iff] at hc
  rw [← (areaSignEquiv A₀ A₁ B₀ B₁ hA₀ (c : ℂ)).finrank_eq]
  exact hc

include hA₀ hA₁ hB₀ hB₁ in
/-- A commutator spectral value is bounded below by positivity of the CHSH square
and bounded above by commutator sign symmetry. -/
theorem areaSpectrumBounds {c : ℝ} (hc : c ∈ spectrum ℝ C) : -4 ≤ c ∧ c ≤ 4 := by
  have lower {x : ℝ} (hx : x ∈ spectrum ℝ C) : -4 ≤ x := by
    obtain ⟨s, _, hsq⟩ := (mem_area_spectrum A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ x).mp hx
    linarith [sq_nonneg s]
  exact ⟨lower hc, by linarith [lower (area_spectrum_neg A₀ A₁ B₀ B₁ hA₀ hc)]⟩

include hA₀ hA₁ hB₀ hB₁ in
/-- In a nonzero commutator sector above the lower endpoint, both real CHSH roots
occur with half the sector dimension. -/
theorem rootsOfArea {c : ℝ} (hc : c ∈ spectrum ℝ C) (hlo : -4 < c) (hne : c ≠ 0) :
    let r := Real.sqrt (4 + c)
    r ∈ spectrum ℝ S ∧ -r ∈ spectrum ℝ S ∧
      Module.finrank ℂ (sector S (r : ℂ)) = Module.finrank ℂ (sector S (-(r : ℂ))) ∧
      Module.finrank ℂ (sector C (c : ℂ)) = 2 * Module.finrank ℂ (sector S (r : ℂ)) := by
  dsimp only
  let r := Real.sqrt (4 + c)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrSq : (r : ℂ) ^ 2 - 4 = c := by
    have h : r ^ 2 = 4 + c := Real.sq_sqrt (by linarith)
    exact_mod_cast (show r ^ 2 - 4 = c by linarith)
  have hr₄ : (r : ℂ) ^ 2 ≠ 4 := by
    intro he
    rw [he, sub_self] at hrSq
    exact hne (by exact_mod_cast hrSq.symm)
  have hd := balancedSectorDimension A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ (r : ℂ) hr' hr₄
  rw [hrSq] at hd
  have heq := (chshSignEquiv A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ (r : ℂ) hr₄).finrank_eq
  refine ⟨?_, ?_, heq, hd⟩
  all_goals
    rw [mem_realSpectrum_iff]
    rw [mem_realSpectrum_iff] at hc
  · change 0 < Module.finrank ℂ (sector S (r : ℂ))
    omega
  · rw [Complex.ofReal_neg]
    change 0 < Module.finrank ℂ (sector S (-(r : ℂ)))
    rw [← heq]
    omega

private theorem euclideanSectorDimension (M : Matrix ι ι ℂ) (s : ℂ) :
    Module.finrank ℂ (eigenspace (Matrix.toEuclideanLin M) s) =
      Module.finrank ℂ (sector M s) := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mem_eigenspace_iff.mpr
      (congrArg e (mem_eigenspace_iff.mp hw) |>.trans (e.map_smul s w))
  · intro hv
    refine ⟨e.symm v, mem_eigenspace_iff.mpr ?_, e.apply_symm_apply v⟩
    apply e.injective
    rw [e.map_smul, e.apply_symm_apply]
    exact mem_eigenspace_iff.mp hv

set_option maxHeartbeats 800000 in
-- The finite eigenvalue sum elaborates several dependent filter equalities.
include hA₀ hA₁ hB₀ hB₁ in
/-- The excess of positive over negative CHSH roots in the zero commutator sector
is half the real trace of the CHSH matrix. -/
theorem zeroSectorTrace :
    (S).trace.re = 2 * ((Module.finrank ℂ (sector S 2) : ℝ) -
      (Module.finrank ℂ (sector S (-2)) : ℝ)) := by
  classical
  have hS := chsh_hermitian A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  let h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let eigenvalue := h.eigenvalues finrank_euclideanSpace
  let mult (x : ℝ) := Module.finrank ℂ (sector S (x : ℂ))
  have count (x : ℝ) :
      (Finset.univ.filter (fun i => eigenvalue i = x)).card = mult x := by
    classical
    have hh := (h.card_filter_eigenvalues_eq finrank_euclideanSpace (x : ℂ)).trans
      (euclideanSectorDimension S (x : ℂ))
    change (Finset.univ.filter (fun i => (eigenvalue i : ℂ) = (x : ℂ))).card = mult x at hh
    rw [← hh]
    congr 1
    exact Finset.filter_congr (fun i _ => Complex.ofReal_inj.symm)
  have trace : (S).trace.re = ∑ i, eigenvalue i := by
    have ht := h.re_trace_eq_sum_eigenvalues finrank_euclideanSpace
    have hm : LinearMap.trace ℂ _ (Matrix.toEuclideanLin S) = (S).trace := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]
    rw [hm] at ht
    exact ht
  let a := Finset.univ.image eigenvalue
  let u : Finset ℝ := insert 2 (insert (-2) (a ∪ a.image Neg.neg))
  have au : a ⊆ u := by
    intro x hx
    simp [u, hx]
  have uNeg (x : ℝ) (hx : x ∈ u) : -x ∈ u := by
    simp only [u, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ha | ⟨y, hy, he⟩
    · simp [u]
    · simp [u]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg ha)))
    · exact au (show -x ∈ a by rw [← he, neg_neg]; exact hy)
  let f (x : ℝ) := (mult x : ℝ) * x
  have hsum : ∑ i, eigenvalue i = ∑ x ∈ u, f x := by
    rw [show (∑ i, eigenvalue i) = ∑ i, (id : ℝ → ℝ) (eigenvalue i) from rfl, Finset.sum_comp]
    simp only [count, nsmul_eq_mul, id_eq]
    change (∑ x ∈ a, f x) = ∑ x ∈ u, f x
    apply Finset.sum_subset au
    intro x _ hx
    have hzero : mult x = 0 := by
      rw [← count]
      apply Finset.card_filter_eq_zero_iff.mpr
      intro i hi he
      exact hx (Finset.mem_image.mpr ⟨i, hi, he⟩)
    simp [f, hzero]
  let w := (u.erase 2).erase (-2)
  have hcancel : ∑ x ∈ w, f x = 0 := by
    refine Finset.sum_involution (fun x _ => -x) ?_ ?_ ?_ (fun x _ => neg_neg x)
    · intro x hx
      have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
      have hs : (x : ℂ) ^ 2 ≠ 4 := by
        intro he
        have hsq : x ^ 2 = 2 ^ 2 := by exact_mod_cast he
        exact (eq_or_eq_neg_of_sq_eq_sq x 2 hsq).elim hx'.1 (Finset.mem_erase.mp hx).1
      have he : mult x = mult (-x) := by
        change Module.finrank ℂ (sector S (x : ℂ)) =
          Module.finrank ℂ (sector S ((-x : ℝ) : ℂ))
        rw [Complex.ofReal_neg]
        exact (chshSignEquiv A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ (x : ℂ) hs).finrank_eq
      simp only [f, ← he, mul_neg, add_neg_cancel]
    · intro x _ hne he
      have hx : x = 0 := by linarith
      exact hne (by simp [f, hx])
    · intro x hx
      have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
      exact Finset.mem_erase.mpr ⟨by simpa using hx'.1,
        Finset.mem_erase.mpr ⟨by simpa [neg_eq_iff_eq_neg] using (Finset.mem_erase.mp hx).1,
        uNeg x hx'.2⟩⟩
  have h₂ : (2 : ℝ) ∈ u := by simp [u]
  have hn₂ : (-2 : ℝ) ∈ u.erase 2 := by simp [u]; norm_num
  rw [trace, hsum, ← Finset.sum_erase_add _ f h₂,
    ← Finset.sum_erase_add _ f hn₂, show (u.erase 2).erase (-2) = w from rfl, hcancel, zero_add]
  have hpos : mult 2 = Module.finrank ℂ (sector S 2) := by
    unfold mult
    norm_cast
  have hneg : mult (-2) = Module.finrank ℂ (sector S (-2)) := by
    have hcast : ((-2 : ℝ) : ℂ) = -2 := by norm_num
    change Module.finrank ℂ (sector S ((-2 : ℝ) : ℂ)) = _
    rw [hcast]
  dsimp only [f]
  rw [hpos, hneg]
  ring

omit [DecidableEq m] [DecidableEq n] in
/-- The CHSH trace is the same four-term expression in the local traces. -/
theorem traceLocal :
    (S).trace = A₀.trace * (B₀.trace + B₁.trace) + A₁.trace * (B₀.trace - B₁.trace) := by
  simp only [chsh, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_kronecker]
  ring

include hA₀ hA₁ hB₀ hB₁ in
private theorem twoPointAreaDimension (N : ℝ) (hN : 0 < N)
    (hC : spectrum ℝ C ⊆ {N, -N}) :
    2 * Module.finrank ℂ (sector C (N : ℂ)) = Fintype.card (m × n) := by
  have hS := chsh_hermitian A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  let b := hS.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℂ ((m × n) → ℂ))
  let E := sector C (N : ℂ)
  let E' := sector C (-(N : ℂ))
  have htop : E ⊔ E' = ⊤ := by
    apply top_unique
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hv : b i ∈ sector S (hS.eigenvalues i : ℂ) :=
      mem_eigenspace_iff.mpr (hS.mulVec_eigenvectorBasis i)
    have ha := area_of_chsh (square_end A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁) hv
    have hr : hS.eigenvalues i ^ 2 - 4 ∈ spectrum ℝ C :=
      (mem_area_spectrum A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ _).mpr
        ⟨_, hS.eigenvalues_mem_spectrum_real i, by ring⟩
    rcases (show hS.eigenvalues i ^ 2 - 4 = N ∨ hS.eigenvalues i ^ 2 - 4 = -N from
      by simpa using hC hr) with he | he
    · have he' : (hS.eigenvalues i : ℂ) ^ 2 - 4 = (N : ℂ) := by exact_mod_cast he
      rw [he'] at ha
      exact (le_sup_left : E ≤ E ⊔ E') ha
    · have he' : (hS.eigenvalues i : ℂ) ^ 2 - 4 = -(N : ℂ) := by exact_mod_cast he
      rw [he'] at ha
      exact (le_sup_right : E' ≤ E ⊔ E') ha
  have hne : (N : ℂ) ≠ -(N : ℂ) := by
    exact_mod_cast (show N ≠ -N by linarith)
  have hd : Disjoint E E' := (eigenspaces_iSupIndep (C).toLin').pairwiseDisjoint hne
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq E E'
  rw [htop, hd.eq_bot, finrank_bot, add_zero, finrank_top,
    Module.finrank_fintype_fun_eq_card] at hdim
  have he := (areaSignEquiv A₀ A₁ B₀ B₁ hA₀ (N : ℂ)).finrank_eq
  change Module.finrank ℂ E = Module.finrank ℂ E' at he
  rw [← he, ← two_mul] at hdim
  exact hdim.symm

include hA₀ hA₁ hB₀ hB₁ in
/-- Under the two-point area hypothesis each nonzero root has one quarter of the
ambient dimension. A root that reaches zero there has one half. -/
theorem twoPointMultiplicity (N : ℝ) (hN : 0 < N)
    (hC : spectrum ℝ C ⊆ {N, -N}) (s : ℝ)
    (hs : s ^ 2 = 4 + N ∨ s ^ 2 = 4 - N) :
    (if s = 0 then 2 else 4) * Module.finrank ℂ (sector S (s : ℂ)) =
      Fintype.card (m × n) := by
  have hd := twoPointAreaDimension A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ N hN hC
  have hsign := (areaSignEquiv A₀ A₁ B₀ B₁ hA₀ (N : ℂ)).finrank_eq
  by_cases hz : s = 0
  · subst s
    have hN' : N = 4 := by rcases hs with hs | hs <;> nlinarith
    subst N
    have hcast : ((4 : ℝ) : ℂ) = 4 := by norm_num
    rw [hsign] at hd
    change 2 * Module.finrank ℂ (sector C (-((4 : ℝ) : ℂ))) = _ at hd
    rw [hcast, lowerEndpoint A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁] at hd
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    change 2 * Module.finrank ℂ (eigenspace (S).toLin' 0) = _
    rwa [eigenspace_zero]
  · have hz' : (s : ℂ) ≠ 0 := by exact_mod_cast hz
    have hs₄ : (s : ℂ) ^ 2 ≠ 4 := by
      intro he
      have he' : s ^ 2 = 4 := by exact_mod_cast he
      rcases hs with hs | hs <;> linarith
    have hbal := balancedSectorDimension A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ (s : ℂ) hz' hs₄
    rcases hs with hs | hs
    · have he : (s : ℂ) ^ 2 - 4 = (N : ℂ) := by
        exact_mod_cast (show s ^ 2 - 4 = N by linarith)
      rw [he] at hbal
      simp only [ite_eq_right hz]
      omega
    · have he : (s : ℂ) ^ 2 - 4 = -(N : ℂ) := by
        exact_mod_cast (show s ^ 2 - 4 = -N by linarith)
      rw [he, ← hsign] at hbal
      simp only [ite_eq_right hz]
      omega

end Multiplicity

end

end D5.S3.QuantumBounds.CHSHSectorMultiplicity
