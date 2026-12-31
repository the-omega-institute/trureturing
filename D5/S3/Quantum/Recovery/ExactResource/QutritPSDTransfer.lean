/- GID: D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Genuine positive-semidefinite rank-one transfer on qutrit support overlaps. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QutritPSDTransfer

abbrev Q := Fin 3

def rankOuter (x : Q → ℂ) : Matrix Q Q ℂ := Matrix.vecMulVec x (star x)

theorem rankOuter_hermitian (x : Q → ℂ) : (rankOuter x)ᴴ = rankOuter x := by
  simp [rankOuter,Matrix.conjTranspose_vecMulVec]

theorem rankOuter_idempotent (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    rankOuter x * rankOuter x = rankOuter x := by
  rw [rankOuter,Matrix.vecMulVec_mul_vecMulVec,hx,one_smul]

def orthProjection (x : Q → ℂ) : Matrix Q Q ℂ := 1 - rankOuter x

theorem orthProjection_hermitian (x : Q → ℂ) :
    (orthProjection x)ᴴ = orthProjection x := by
  simp [orthProjection,rankOuter_hermitian]

theorem orthProjection_idempotent (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    orthProjection x * orthProjection x = orthProjection x := by
  rw [orthProjection, sub_mul, mul_sub, mul_sub, rankOuter_idempotent _ hx]
  simp

theorem outer_mulVec (W : Matrix Q Q ℂ) (x : Q → ℂ) :
    rankOuter (W *ᵥ x) = W * rankOuter x * Wᴴ := by
  rw [rankOuter,rankOuter,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose,star_star]

/-- Genuine positive semidefinite rank-one removal from a Gram matrix with a
    unit preimage: the residual is a Gram matrix of the complementary projection. -/
theorem gram_sub_outer_psd (W : Matrix Q Q ℂ) (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (W * Wᴴ - rankOuter (W *ᵥ x)).PosSemidef := by
  have he : (W * orthProjection x) * (W * orthProjection x)ᴴ =
      W * Wᴴ - rankOuter (W *ᵥ x) := by
    rw [Matrix.conjTranspose_mul, orthProjection_hermitian, Matrix.mul_assoc W,
      ← Matrix.mul_assoc (orthProjection x), orthProjection_idempotent _ hx,
      ← Matrix.mul_assoc W, orthProjection, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, ← outer_mulVec]
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Rank at least two gives a nonzero image vector vanishing in a prescribed
    coordinate, by rank-nullity in the actual matrix image. -/
theorem range_zero_coordinate (W : Matrix Q Q ℂ)
    (h : 2 ≤ Module.finrank ℂ (LinearMap.range W.mulVecLin)) (d : Q) :
    ∃ x : Q → ℂ, W *ᵥ x ≠ 0 ∧ (W *ᵥ x) d = 0 := by
  let R := LinearMap.range W.mulVecLin
  let g : R →ₗ[ℂ] ℂ := (LinearMap.proj d).comp R.subtype
  have hr := g.finrank_range_add_finrank_ker
  have hr1 : Module.finrank ℂ (LinearMap.range g) ≤ 1 := by
    simpa using (Submodule.finrank_le (LinearMap.range g))
  have hk : g.ker ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ (LinearMap.ker g) = 0 :=
      Submodule.finrank_eq_zero.mpr he
    change 2 ≤ Module.finrank ℂ R at h
    omega
  have hv : ∃ v : R, v ∈ g.ker ∧ v ≠ 0 := by
    by_contra hn
    apply hk
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra hvn
    exact hn ⟨v,hv,hvn⟩
  obtain ⟨v,hvg,hvn⟩ := hv
  obtain ⟨x,hx⟩ := v.property
  refine ⟨x, ?_, ?_⟩
  · intro hz
    apply hvn
    apply Subtype.ext
    simpa [Matrix.mulVecLin_apply,hz] using hx.symm
  · have hg : (v : Q → ℂ) d = 0 := hvg
    rw [← hx] at hg
    exact hg

theorem normalize_preimage (x : Q → ℂ) (hx : x ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ star (a • x) ⬝ᵥ (a • x) = 1 := by
  let N := ∑ i : Q, Complex.normSq (x i)
  have hp : 0 < N := by
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (x i))
    have hex : ∃ i, x i ≠ 0 := by
      by_contra h
      apply hx
      funext i
      by_contra hn
      exact h ⟨i,hn⟩
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun hz => hi (Complex.normSq_eq_zero.mp hz)))⟩
  let t : ℝ := Real.sqrt N
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have htt : t*t=N := Real.mul_self_sqrt hp.le
  refine ⟨((t : ℂ)⁻¹), inv_ne_zero (by exact_mod_cast ht), ?_⟩
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  calc
    star ((t : ℂ)⁻¹ • x) ⬝ᵥ ((t : ℂ)⁻¹ • x) =
      (∑ i : Q, (((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * (star (x i) * x i))) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_inv₀,
          Complex.star_def,Complex.conj_ofReal]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * (N : ℂ) := by
      rw [← Finset.mul_sum]
      congr 1
      change _ = Complex.ofRealHom (∑ i : Q, Complex.normSq (x i))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (starRingEnd ℂ) (x i) * x i = (Complex.normSq (x i) : ℂ)
      rw [← Complex.mul_conj]
      ring
    _ = 1 := by
      rw [← htt, Complex.ofReal_mul]
      calc
        ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * ((t : ℂ) * (t : ℂ)) =
          ((t : ℂ)⁻¹ * (t : ℂ)) * ((t : ℂ)⁻¹ * (t : ℂ)) := by ring
        _ = 1 := by simp [htc]

theorem actual_rank_two_transfer (W : Matrix Q Q ℂ)
    (h : 2 ≤ Module.finrank ℂ (LinearMap.range W.mulVecLin)) (d : Q) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ v d = 0 ∧
      (W * Wᴴ - rankOuter v).PosSemidef := by
  obtain ⟨x,hx,hxd⟩ := range_zero_coordinate W h d
  have hxne : x ≠ 0 := by
    intro he
    apply hx
    simp [he]
  obtain ⟨a,ha,hunit⟩ := normalize_preimage x hxne
  refine ⟨W *ᵥ (a • x), ?_, ?_, gram_sub_outer_psd W (a • x) hunit⟩
  · rw [Matrix.mulVec_smul]
    exact smul_ne_zero ha hx
  · rw [Matrix.mulVec_smul]
    simp [hxd]

/-- Spectral square-root factorization for the actual finite complex PSD block. -/
theorem psd_gram_factor (B : Matrix Q Q ℂ) (hB : B.PosSemidef) :
    ∃ W : Matrix Q Q ℂ, B = W * Wᴴ := by
  let U : Matrix Q Q ℂ := hB.1.eigenvectorUnitary
  let D : Matrix Q Q ℂ := Matrix.diagonal (fun i => (Real.sqrt (hB.1.eigenvalues i) : ℂ))
  have hD : Dᴴ = D := by
    simp [D,Matrix.diagonal_conjTranspose,Complex.conj_ofReal]
  have hDD : D*D = Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hB.eigenvalues_nonneg i)]
  refine ⟨U*D,?_⟩
  calc
    B = U * Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using hB.1.spectral_theorem
    _ = U * (D*D) * Uᴴ := by rw [hDD]
    _ = (U*D)*(U*D)ᴴ := by
      rw [Matrix.conjTranspose_mul,hD]
      simp [Matrix.mul_assoc]

/-- Any positive semidefinite block of rank at least two admits nonzero
    positive-semidefinite rank-one removal vanishing at any one given coordinate.
    This is the actual PSD transfer required by the Hamming-neighbor upper bound. -/
theorem psd_rank_two_transfer (B : Matrix Q Q ℂ) (hB : B.PosSemidef)
    (hr : 2 ≤ B.rank) (d : Q) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ v d = 0 ∧ (B - rankOuter v).PosSemidef := by
  obtain ⟨W,hW⟩ := psd_gram_factor B hB
  have hw : 2 ≤ W.rank := by
    rw [hW] at hr
    exact hr.trans (Matrix.rank_mul_le_left W Wᴴ)
  rw [hW]
  exact actual_rank_two_transfer W hw d

/-- Full-rank positive semidefinite block allows removal supported on any
    prescribed single coordinate (the actual strictly incoherent overlap). -/
theorem psd_rank_three_transfer (B : Matrix Q Q ℂ) (hB : B.PosSemidef)
    (hr : 3 ≤ B.rank) (d : Q) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ (∀ c, c ≠ d → v c = 0) ∧ (B-rankOuter v).PosSemidef := by
  obtain ⟨W,hW⟩ := psd_gram_factor B hB
  have hw : 3 ≤ W.rank := by
    rw [hW] at hr
    exact hr.trans (Matrix.rank_mul_le_left W Wᴴ)
  have htop : LinearMap.range W.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (LinearMap.range W.mulVecLin)
    have hn : Module.finrank ℂ (Q → ℂ) = 3 := by simp
    change 3 ≤ Module.finrank ℂ (LinearMap.range W.mulVecLin) at hw
    omega
  have hmem : (Pi.single d (1:ℂ) : Q → ℂ) ∈ LinearMap.range W.mulVecLin := by simp [htop]
  obtain ⟨x,hx⟩ := hmem
  have hsingle : (Pi.single d (1:ℂ) : Q → ℂ) ≠ 0 := by
    intro h
    have hd := congrFun h d
    simp at hd
  have hxne : x ≠ 0 := by
    intro h
    apply hsingle
    rw [← hx,h,map_zero]
  obtain ⟨a,ha,hunit⟩ := normalize_preimage x hxne
  have hv : W *ᵥ x = (Pi.single d (1:ℂ) : Q → ℂ) := hx
  refine ⟨W *ᵥ (a • x), ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul,hv]
    exact smul_ne_zero ha hsingle
  · intro c hc
    rw [Matrix.mulVec_smul,hv]
    simp [Pi.single_eq_of_ne hc]
  · rw [hW]
    exact gram_sub_outer_psd W (a • x) hunit

end D5.S3.Quantum.Recovery.ExactResource.QutritPSDTransfer
