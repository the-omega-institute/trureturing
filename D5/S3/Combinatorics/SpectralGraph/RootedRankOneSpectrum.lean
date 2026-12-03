/- GID: D5/S3/Combinatorics/SpectralGraph/RootedRankOneSpectrum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/RootedRankOneSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simple spectrum and positive spectral exclusion for the rooted rank-one augmentation. -/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! The rank-one update in the odd twin-graph quotient for Aguilar's conjecture. -/

public section

set_option autoImplicit false

noncomputable section

open Matrix Module.End

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank-one direction in the basis consisting of the old coordinates and the apex. -/
@[expose] def apexDirection (r : ι) (a : ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim (Pi.single r 1) (fun _ => a)

/-- Append a zero apex and add the outer product of the rank-one direction with itself. -/
@[expose] def apexRankOne (L : Matrix ι ι ℝ) (r : ι) (a : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks L 0 0 0 + vecMulVec (apexDirection r a) (apexDirection r a)

private theorem outer_mulVec {n : Type*} [Fintype n] (v x : n → ℝ) :
    vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

private theorem apexRankOne_mulVec (L : Matrix ι ι ℝ) (r : ι) (a : ℝ) (x : ι ⊕ Unit → ℝ) :
    apexRankOne L r a *ᵥ x =
      Sum.elim (L *ᵥ (x ∘ Sum.inl)) 0 +
        (x (Sum.inl r) + a * x (Sum.inr ())) • apexDirection r a := by
  rw [apexRankOne, add_mulVec, fromBlocks_mulVec, outer_mulVec]
  have hPair : apexDirection r a ⬝ᵥ x = x (Sum.inl r) + a * x (Sum.inr ()) := by
    conv_lhs => rw [apexDirection, ← Sum.elim_comp_inl_inr x, sumElim_dotProduct_sumElim]
    rw [single_dotProduct, one_mul]
    simp [dotProduct]
  rw [hPair]
  simp

private theorem apexRankOne_posSemidef {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) (r : ι) (a : ℝ) : (apexRankOne L r a).PosSemidef := by
  have hBlock : (fromBlocks L 0 0 (0 : Matrix Unit Unit ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      show (fromBlocks L 0 0 (0 : Matrix Unit Unit ℝ)).transpose = _
      rw [fromBlocks_transpose, hL.isHermitian.isSymm.eq]
      simp
    · intro x
      rw [star_trivial, fromBlocks_mulVec]
      simp only [zero_mulVec, add_zero]
      conv =>
        rhs
        arg 1
        rw [← Sum.elim_comp_inl_inr x]
      rw [sumElim_dotProduct_sumElim]
      simpa only [dotProduct_zero, add_zero, star_trivial] using
        hL.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  exact hBlock.add (by simpa only [star_trivial] using
    posSemidef_vecMulVec_self_star (apexDirection r a))

private theorem eigenvalue_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {μ : ℝ} {x : n → ℝ}
    (hx : x ≠ 0) (hEigen : M *ᵥ x = μ • x) : 0 ≤ μ := by
  have hQ := hM.dotProduct_mulVec_nonneg x
  rw [star_trivial, hEigen, dotProduct_smul, smul_eq_mul] at hQ
  have hPos : 0 < x ⬝ᵥ x := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    · exact Ne.symm (dotProduct_self_eq_zero.not.mpr hx)
  exact nonneg_of_mul_nonneg_left hQ hPos

private theorem apex_coord_ne_zero {L : Matrix ι ι ℝ} {r : ι} {a : ℝ}
    (ha : a ≠ 0) (hL : (apexRankOne L r a).PosSemidef)
    (hKer : LinearMap.ker L.mulVecLin = ℝ ∙ (fun _ : ι => (1 : ℝ)))
    (hRoot : ∀ (μ : ℝ) (_ : 0 < μ) (z : ι → ℝ),
      L *ᵥ z = μ • z → z ≠ 0 → z r ≠ 0)
    {μ : ℝ} {x : ι ⊕ Unit → ℝ}
    (hEigen : apexRankOne L r a *ᵥ x = μ • x) (hx : x ≠ 0) :
    x (Sum.inr ()) ≠ 0 := by
  intro hApex
  have hμ := eigenvalue_nonneg hL hx hEigen
  rw [apexRankOne_mulVec] at hEigen
  have hRootZero : x (Sum.inl r) = 0 := by
    have h := congrFun hEigen (Sum.inr ())
    have h' : x (Sum.inl r) * a = 0 := by
      simpa [apexDirection, hApex] using h
    exact (mul_eq_zero.mp h').resolve_right ha
  have hLeft : L *ᵥ (x ∘ Sum.inl) = μ • (x ∘ Sum.inl) := by
    funext i
    simpa [hApex, hRootZero] using congrFun hEigen (Sum.inl i)
  have hLeftZero : x ∘ Sum.inl = 0 := by
    rcases hμ.eq_or_lt with hZero | hPos
    · have hk : x ∘ Sum.inl ∈ LinearMap.ker L.mulVecLin := by
        simpa [← hZero, LinearMap.mem_ker, mulVecLin_apply] using hLeft
      rw [hKer, Submodule.mem_span_singleton] at hk
      obtain ⟨c, hc⟩ := hk
      have hc0 : c = 0 := by
        simpa [hRootZero] using congrFun hc r
      rw [← hc, hc0, zero_smul]
    · by_contra hn
      exact hRoot μ hPos _ hLeft hn hRootZero
  apply hx
  rw [← Sum.elim_comp_inl_inr x, hLeftZero]
  funext i
  cases i with
  | inl _ => rfl
  | inr j => cases j; exact hApex

omit [DecidableEq ι] in
private theorem apex_eigenspace_finrank_le_one {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hApex : ∀ (μ : ℝ) (x : ι ⊕ Unit → ℝ),
      M *ᵥ x = μ • x → x ≠ 0 → x (Sum.inr ()) ≠ 0) (μ : ℝ) :
    Module.finrank ℝ (eigenspace M.mulVecLin μ) ≤ 1 := by
  let ev : eigenspace M.mulVecLin μ →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (Sum.inr ())).comp (eigenspace M.mulVecLin μ).subtype
  have hInj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact hApex μ x (mem_eigenspace_iff.mp x.property) hn hx
  simpa using LinearMap.finrank_le_finrank_of_injective hInj

private theorem apex_charpoly_nodup {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hM : M.IsHermitian)
    (hApex : ∀ (μ : ℝ) (x : ι ⊕ Unit → ℝ),
      M *ᵥ x = μ • x → x ≠ 0 → x (Sum.inr ()) ≠ 0) :
    M.charpoly.roots.Nodup := by
  rw [hM.roots_charpoly_eq_eigenvalues, Fintype.nodup_map_univ_iff_injective]
  change Function.Injective hM.eigenvalues
  intro i j hij
  by_contra hne
  let b := hM.eigenvectorBasis
  let u : ι ⊕ Unit → ℝ := (b i).ofLp
  let v : ι ⊕ Unit → ℝ := (b j).ofLp
  let w := v (Sum.inr ()) • u - u (Sum.inr ()) • v
  have hu : M *ᵥ u = hM.eigenvalues i • u := hM.mulVec_eigenvectorBasis i
  have hv : M *ᵥ v = hM.eigenvalues i • v := hij ▸ hM.mulVec_eigenvectorBasis j
  have hW : M *ᵥ w = hM.eigenvalues i • w := by
    simp only [w, mulVec_sub, mulVec_smul, hu, hv, smul_sub, smul_smul]
    rw [mul_comm (v (Sum.inr ())) _, mul_comm (u (Sum.inr ())) _]
  have hw0 : w = 0 := by
    by_contra hw
    exact hApex _ w hW hw (by simp [w, mul_comm])
  have hRel : v (Sum.inr ()) • b i = u (Sum.inr ()) • b j := by
    apply WithLp.ofLp_injective 2
    simpa only [WithLp.ofLp_smul] using sub_eq_zero.mp hw0
  have hc := congrArg (fun z => b.toBasis.repr z i) hRel
  have hv0 : v (Sum.inr ()) = 0 := by
    simpa [Module.Basis.repr_self, hne] using hc
  have hvne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).not.mpr (b.orthonormal.ne_zero j)
  exact hApex _ v hv hvne hv0

private theorem apex_ker {L : Matrix ι ι ℝ} {r : ι} {a : ℝ} (ha : a ≠ 0)
    (hKer : LinearMap.ker L.mulVecLin = ℝ ∙ (fun _ : ι => (1 : ℝ))) :
    LinearMap.ker (apexRankOne L r a).mulVecLin =
      ℝ ∙ Sum.elim (fun _ : ι => -a) (fun _ : Unit => 1) := by
  have hOne : L *ᵥ (fun _ => 1) = 0 :=
    LinearMap.mem_ker.mp (hKer.symm ▸ Submodule.mem_span_singleton_self _)
  apply le_antisymm
  · intro x hx
    have hX : apexRankOne L r a *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    rw [apexRankOne_mulVec] at hX
    have hPair : x (Sum.inl r) + a * x (Sum.inr ()) = 0 := by
      have h := congrFun hX (Sum.inr ())
      have h' : (x (Sum.inl r) + a * x (Sum.inr ())) * a = 0 := by
        simpa [apexDirection] using h
      exact (mul_eq_zero.mp h').resolve_right ha
    rw [hPair, zero_smul, add_zero] at hX
    have hOld : x ∘ Sum.inl ∈ LinearMap.ker L.mulVecLin :=
      LinearMap.mem_ker.mpr (congrArg (fun z => z ∘ Sum.inl) hX)
    rw [hKer, Submodule.mem_span_singleton] at hOld
    obtain ⟨c, hc⟩ := hOld
    have hc' (i : ι) : c = x (Sum.inl i) := by simpa using congrFun hc i
    refine Submodule.mem_span_singleton.mpr ⟨x (Sum.inr ()), ?_⟩
    funext i
    cases i with
    | inl i =>
      change x (Sum.inr ()) * -a = x (Sum.inl i)
      rw [← hc' i, hc' r, mul_neg, mul_comm (x (Sum.inr ())) a]
      exact (eq_neg_of_add_eq_zero_left hPair).symm
    | inr j => cases j; simp
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rw [LinearMap.mem_ker, mulVecLin_apply, apexRankOne_mulVec]
    have hLeft : L *ᵥ ((Sum.elim (fun _ : ι => -a) (fun _ : Unit => (1 : ℝ))) ∘ Sum.inl) =
        0 := by
      have hCoords :
          (Sum.elim (fun _ : ι => -a) (fun _ : Unit => (1 : ℝ))) ∘ Sum.inl =
            (-a) • (fun _ => (1 : ℝ)) := by
        funext i
        simp
      rw [hCoords, mulVec_smul, hOne, smul_zero]
    rw [hLeft]
    simp

private theorem excludes_old_positive {L : Matrix ι ι ℝ} {r : ι} {a : ℝ} (hL : L.IsSymm)
    (hRoot : ∀ (μ : ℝ) (_ : 0 < μ) (z : ι → ℝ),
      L *ᵥ z = μ • z → z ≠ 0 → z r ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) {z : ι → ℝ}
    (hz : L *ᵥ z = μ • z) (hz0 : z ≠ 0) :
    eigenspace (apexRankOne L r a).mulVecLin μ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  have hEigen : apexRankOne L r a *ᵥ x = μ • x := mem_eigenspace_iff.mp hx
  rw [apexRankOne_mulVec] at hEigen
  let q := x (Sum.inl r) + a * x (Sum.inr ())
  have hLeft : L *ᵥ (x ∘ Sum.inl) + q • Pi.single r 1 = μ • (x ∘ Sum.inl) := by
    funext i
    exact congrFun hEigen (Sum.inl i)
  have hSymm : z ⬝ᵥ (L *ᵥ (x ∘ Sum.inl)) = μ * (z ⬝ᵥ (x ∘ Sum.inl)) := by
    rw [hL.dotProduct_mulVec_comm, hz, dotProduct_smul, smul_eq_mul, dotProduct_comm z]
  have h := congrArg (dotProduct z) hLeft
  simp only [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, hSymm,
    add_eq_left] at h
  have hq : q = 0 := (mul_eq_zero.mp h).resolve_right (hRoot μ hμ z hz hz0)
  have hApex : x (Sum.inr ()) = 0 := by
    have h' : q * a = μ * x (Sum.inr ()) := by
      simpa [apexDirection, q] using congrFun hEigen (Sum.inr ())
    rw [hq, zero_mul] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left hμ.ne'
  have hr : (x ∘ Sum.inl) r = 0 := by simpa [q, hApex] using hq
  have hOld : L *ᵥ (x ∘ Sum.inl) = μ • (x ∘ Sum.inl) := by simpa [hq] using hLeft
  have hOldZero : x ∘ Sum.inl = 0 := by
    by_contra hn
    exact hRoot μ hμ _ hOld hn hr
  rw [← Sum.elim_comp_inl_inr x, hOldZero]
  funext i
  cases i with
  | inl _ => rfl
  | inr j => cases j; exact hApex

/-- The augmented matrix is positive semidefinite with simple spectrum. Its kernel is generated
by the vector with constant old coordinate `-a` and apex coordinate `1`. Its positive spectrum
is disjoint from the old positive spectrum. The root condition already implies simplicity of
the old positive eigenvalues. -/
theorem apexRankOne_simple_spectrum (L : Matrix ι ι ℝ) (r : ι) {a : ℝ} (ha : a ≠ 0)
    (hL : L.PosSemidef)
    (hKer : LinearMap.ker L.mulVecLin = ℝ ∙ (fun _ : ι => (1 : ℝ)))
    (hRoot : ∀ (μ : ℝ) (_ : 0 < μ) (z : ι → ℝ),
      L *ᵥ z = μ • z → z ≠ 0 → z r ≠ 0) :
    let M := apexRankOne L r a
    M.PosSemidef ∧ M.charpoly.Splits ∧ M.charpoly.roots.Nodup ∧
      (∀ μ : ℝ, Module.finrank ℝ (eigenspace M.mulVecLin μ) ≤ 1) ∧
      LinearMap.ker M.mulVecLin = ℝ ∙ Sum.elim (fun _ : ι => -a) (fun _ : Unit => 1) ∧
      (∀ μ : ℝ, 0 < μ → HasEigenvalue L.mulVecLin μ → ¬ HasEigenvalue M.mulVecLin μ) := by
  dsimp only
  have hM := apexRankOne_posSemidef hL r a
  have hApex (μ : ℝ) (x : ι ⊕ Unit → ℝ) :=
    apex_coord_ne_zero ha hM hKer hRoot (μ := μ) (x := x)
  refine ⟨hM, hM.isHermitian.splits_charpoly, apex_charpoly_nodup hM.isHermitian hApex,
    apex_eigenspace_finrank_le_one hApex, apex_ker ha hKer, ?_⟩
  intro μ hμ hOld hNew
  obtain ⟨z, hz, hz0⟩ := hOld.exists_hasEigenvector
  exact hNew (excludes_old_positive hL.isHermitian.isSymm hRoot hμ
    (mem_eigenspace_iff.mp hz) hz0)

end D5.S3.Combinatorics.SpectralGraph.Aguilar
