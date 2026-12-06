/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaSplitSpectrum
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaSplitSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A characteristic root yields a direct sum or the regular Jordan class. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaDirectSum
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! A characteristic root yields a direct sum or the regular Jordan class. -/

set_option autoImplicit false

noncomputable section

namespace Camina.Counterexample

open scoped MatrixGroups
open Matrix Module Polynomial

private abbrev V := Fin 3 → Field64
private abbrev EndV := Module.End Field64 V
local notation "Mat" => Matrix (Fin 3) (Fin 3) Field64

private def action (a : Linear) : EndV := (a : Mat).toLin'

private theorem finrank_V : finrank Field64 V = 3 := by
  simp [V]

/-- The conjugating unit is the coordinate equivalence of the chosen basis. -/
private theorem exists_conjugate_matrix (a : Linear) (b : Basis (Fin 3) Field64 V) :
    ∃ g : Linear, ((g * a * g⁻¹ : Linear) : Mat) =
      LinearMap.toMatrix b b (action a) := by
  let e := LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun
  let g : Linear := GeneralLinearGroup.toLin.symm e
  have hg : GeneralLinearGroup.toLin g = e := MulEquiv.apply_symm_apply _ _
  refine ⟨g, Matrix.toLin'.injective ?_⟩
  change ((GeneralLinearGroup.toLin (g * a * g⁻¹)).val : EndV) = _
  rw [map_mul, map_mul, map_inv, hg, LinearMap.toMatrix, LinearEquiv.trans_apply,
    Matrix.toLin'_toMatrix']
  rfl

/-- Projective classes of invertible matrices with a one-dimensional block. -/
private def HasOneTwoBlock (x : Projective) : Prop :=
  ∃ (a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ : Field64)
    (ha : (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂).det ≠ 0),
    IsConj x (ProjGenLinGroup.mk
      (GeneralLinearGroup.mkOfDetNeZero (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) ha))

/-- A complementary invariant line and plane give the concrete block matrix. -/
private theorem oneTwoBlock_of_invariant_line (a : Linear)
    (L W : Submodule Field64 V) (hcomp : IsCompl L W) (hL : finrank Field64 L = 1)
    (hstableL : ∀ v ∈ L, action a v ∈ L) (hstableW : ∀ v ∈ W, action a v ∈ W) :
    HasOneTwoBlock (ProjGenLinGroup.mk a) := by
  have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
  rw [finrank_V] at hsum
  have hW : finrank Field64 W = 2 := by omega
  let bL := finBasisOfFinrankEq Field64 L hL
  let bW := finBasisOfFinrankEq Field64 W hW
  let e := L.prodEquivOfIsCompl W hcomp
  let s : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let b := ((bL.prod bW).map e).reindex s
  let M := LinearMap.toMatrix b b (action a)
  have hoffL (i : Fin 1) (j : Fin 2) : M (s (Sum.inr j)) (s (Sum.inl i)) = 0 := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    change b.repr (action a (b (s (Sum.inl i)))) (s (Sum.inr j)) = 0
    rw [Basis.reindex_apply, Basis.repr_reindex_apply, s.symm_apply_apply, s.symm_apply_apply]
    rw [Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    have hv : action a (bL i : V) ∈ L := hstableL _ (bL i).property
    change (bL.prod bW).repr (e.symm (action a (bL i : V))) (Sum.inr j) = 0
    rw [Basis.prod_repr_inr, (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero
      L W hcomp).2 hv, map_zero, Finsupp.zero_apply]
  have hoffW (i : Fin 1) (j : Fin 2) : M (s (Sum.inl i)) (s (Sum.inr j)) = 0 := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    change b.repr (action a (b (s (Sum.inr j)))) (s (Sum.inl i)) = 0
    rw [Basis.reindex_apply, Basis.repr_reindex_apply, s.symm_apply_apply, s.symm_apply_apply]
    rw [Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    have hv : action a (bW j : V) ∈ W := hstableW _ (bW j).property
    change (bL.prod bW).repr (e.symm (action a (bW j : V))) (Sum.inl i) = 0
    rw [Basis.prod_repr_inl, (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero
      L W hcomp).2 hv, map_zero, Finsupp.zero_apply]
  have hshape : M = oneTwoBlock (M 0 0) (M 1 1) (M 1 2) (M 2 1) (M 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hoffW 0 0
    · exact hoffW 0 1
    · exact hoffL 0 0
    · rfl
    · rfl
    · exact hoffL 0 1
    · rfl
    · rfl
  obtain ⟨g, hg⟩ := exists_conjugate_matrix a b
  change ((g * a * g⁻¹ : Linear) : Mat) = M at hg
  have hmat := hg.trans hshape
  have hdet : (oneTwoBlock (M 0 0) (M 1 1) (M 1 2) (M 2 1) (M 2 2)).det ≠ 0 := by
    rw [← hmat]
    exact GeneralLinearGroup.det_ne_zero _
  refine ⟨_, _, _, _, _, hdet, ProjGenLinGroup.mk.map_isConj ?_⟩
  exact isConj_iff.mpr ⟨g, Units.ext hmat⟩

private theorem oneTwoBlock_of_invariant_complements (a : Linear)
    (P Q : Submodule Field64 V) (hcomp : IsCompl P Q)
    (hP : 0 < finrank Field64 P) (hQ : 0 < finrank Field64 Q)
    (hstableP : ∀ v ∈ P, action a v ∈ P) (hstableQ : ∀ v ∈ Q, action a v ∈ Q) :
    HasOneTwoBlock (ProjGenLinGroup.mk a) := by
  have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
  rw [finrank_V] at hsum
  by_cases h : finrank Field64 P = 1
  · exact oneTwoBlock_of_invariant_line a P Q hcomp h hstableP hstableQ
  · exact oneTwoBlock_of_invariant_line a Q P hcomp.symm (by omega) hstableQ hstableP

/-- A square-zero endomorphism has a line in its kernel disjoint from its range.
Enlarging the range to a complement of the line preserves invariance. -/
private theorem oneTwoBlock_of_square_zero (a : Linear) (μ : Field64)
    (h : (action a - μ • (1 : EndV)) ^ 2 = 0) :
    HasOneTwoBlock (ProjGenLinGroup.mk a) := by
  let N := action a - μ • (1 : EndV)
  have hrk : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      have hv := LinearMap.congr_fun h v
      simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using hv)
  have hdim := N.finrank_range_add_finrank_ker
  rw [finrank_V] at hdim
  have hrank : finrank Field64 (LinearMap.range N) ≤ 1 := by
    have hle := Submodule.finrank_mono hrk
    omega
  have hnot : ¬LinearMap.ker N ≤ LinearMap.range N := by
    intro hle'
    have := Submodule.finrank_mono hle'
    omega
  obtain ⟨v, hv, hv'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let L : Submodule Field64 V := Field64 ∙ v
  have hL : L ≤ LinearMap.ker N := (Submodule.span_singleton_le_iff_mem _ _).2 hv
  have hv₀ : v ≠ 0 := fun h₀ => hv' (h₀ ▸ (LinearMap.range N).zero_mem)
  obtain ⟨W, hW, hcomp⟩ := (Submodule.disjoint_span_singleton_of_notMem hv').exists_isCompl
  have hadd (x : V) : action a x = N x + μ • x := by
    simp [N, sub_add_cancel]
  apply oneTwoBlock_of_invariant_line a L W hcomp.symm (finrank_span_singleton hv₀)
  · intro x hx
    rw [hadd, LinearMap.mem_ker.mp (hL hx), zero_add]
    exact L.smul_mem _ hx
  · intro x hx
    rw [hadd]
    exact W.add_mem (hW (LinearMap.mem_range_self N x)) (W.smul_mem _ hx)

/-- Fitting's decomposition splits off the entire generalized eigenspace of μ.
Its dimension is the root multiplicity, so a proper nonzero primary part
gives complementary invariant subspaces of dimensions one and two. -/
private theorem oneTwoBlock_of_proper_primary (a : Linear) (μ : Field64)
    (hpos : 0 < (action a).charpoly.rootMultiplicity μ)
    (hlt : (action a).charpoly.rootMultiplicity μ < 3) :
    HasOneTwoBlock (ProjGenLinGroup.mk a) := by
  let N := action a - μ • (1 : EndV)
  let P := (action a).maxGenEigenspace μ
  let Q := ⨅ k : ℕ, LinearMap.range (N ^ k)
  have hPker : P = ⨆ k : ℕ, LinearMap.ker (N ^ k) := by
    dsimp only [P]
    rw [Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero]
    simp [N, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat]
  have hcomp : IsCompl P Q := hPker.symm ▸ N.isCompl_iSup_ker_pow_iInf_range_pow
  have hPd : finrank Field64 P = (action a).charpoly.rootMultiplicity μ :=
    LinearMap.finrank_maxGenEigenspace_eq _ _
  have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
  rw [finrank_V, hPd] at hsum
  apply oneTwoBlock_of_invariant_complements a P Q hcomp (by omega) (by omega)
  · exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) _
  · intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro k
    obtain ⟨y, hy⟩ := hx k
    have hcomm : Commute (N ^ k) (action a) := by
      have hN : Commute (action a) N :=
        (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
      exact (hN.pow_right k).symm
    refine ⟨action a y, ?_⟩
    simpa only [Module.End.mul_apply, hy] using LinearMap.congr_fun hcomm.eq y


/-- The successive images of a vector with nonzero second image give a basis. -/
private theorem exists_regular_nilpotent_basis (N : EndV)
    (h₃ : N ^ 3 = 0) (h₂ : N ^ 2 ≠ 0) :
    ∃ b : Basis (Fin 3) Field64 V,
      LinearMap.toMatrix b b N = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
  have hnot : ¬∀ v : V, N (N v) = 0 := fun h =>
    h₂ (LinearMap.ext fun v => by
      simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using h v)
  obtain ⟨v, hv⟩ := not_forall.mp hnot
  have hNv : N (N (N v)) = 0 := by
    simpa only [pow_three, Module.End.mul_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun h₃ v
  let w : Fin 3 → V := ![N (N v), N v, v]
  have hli : LinearIndependent Field64 w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three] at hc
    change c 0 • N (N v) + c 1 • N v + c 2 • v = 0 at hc
    have hfirst : c 1 • N (N v) + c 2 • N v = 0 := by
      simpa only [map_add, map_smul, hNv, smul_zero, zero_add, map_zero]
        using congrArg (fun x : V => N x) hc
    have hsecond : c 2 • N (N v) = 0 := by
      simpa only [map_add, map_smul, hNv, smul_zero, zero_add, map_zero]
        using congrArg (fun x : V => N x) hfirst
    have hc₂ : c 2 = 0 := (smul_eq_zero.mp hsecond).resolve_right hv
    have hc₁ : c 1 = 0 := by
      apply (smul_eq_zero.mp ?_).resolve_right hv
      simpa only [hc₂, zero_smul, add_zero] using hfirst
    have hc₀ : c 0 = 0 := by
      apply (smul_eq_zero.mp ?_).resolve_right hv
      simpa only [hc₂, hc₁, zero_smul, add_zero] using hc
    intro i
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [finrank_V, Fintype.card_fin])
  have hb : (b : Fin 3 → V) = w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb₀ : N (b 0) = 0 := by rw [congrFun hb 0]; exact hNv
  have hb₁ : N (b 1) = b 0 := by rw [congrFun hb 1, congrFun hb 0]; rfl
  have hb₂ : N (b 2) = b 1 := by rw [congrFun hb 2, congrFun hb 1]; rfl
  refine ⟨b, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hb₀, hb₁, hb₂]

/-- The concrete carrier of the Jordan unit defined in the candidate bridge. -/
private theorem jordan_carrier : (jordan : Mat) = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
  change (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)).map
    (algebraMap (ZMod 2) Field64) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem jordanProjective_of_regular_nilpotent (a : Linear) (μ : Field64) (hμ : μ ≠ 0)
    (h₃ : (action a - μ • (1 : EndV)) ^ 3 = 0)
    (h₂ : (action a - μ • (1 : EndV)) ^ 2 ≠ 0) :
    IsConj (ProjGenLinGroup.mk a) jordanProjective := by
  let N := action a - μ • (1 : EndV)
  let M : EndV := μ⁻¹ • N
  have hM₃ : M ^ 3 = 0 := by
    dsimp only [M, N]
    rw [smul_pow, h₃, smul_zero]
  have hM₂ : M ^ 2 ≠ 0 := by
    dsimp only [M, N]
    rw [smul_pow]
    exact smul_ne_zero (pow_ne_zero _ (inv_ne_zero hμ)) h₂
  obtain ⟨b, hb⟩ := exists_regular_nilpotent_basis M hM₃ hM₂
  have hA : action a = μ • (M + 1) := by
    dsimp only [M, N]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul, sub_add_cancel]
  have hmat : LinearMap.toMatrix b b (action a) = μ • (jordan : Mat) := by
    rw [hA, map_smul, map_add, LinearMap.toMatrix_one, hb, jordan_carrier]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨g, hg⟩ := exists_conjugate_matrix a b
  change IsConj (ProjGenLinGroup.mk a) (ProjGenLinGroup.mk jordan)
  apply (pgl_isConj_mk_iff a jordan).2
  refine ⟨g, Units.mk0 μ hμ, Units.ext ?_⟩
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar, hg, hmat]
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]
  rfl

/-- A linear representative whose characteristic polynomial has a root is
projectively conjugate to an invertible one-plus-two block or the regular
unipotent Jordan block. -/
private theorem split_spectrum_projective_cases (a : Linear) {μ : Field64}
    (hroot : (a : Matrix (Fin 3) (Fin 3) Field64).charpoly.IsRoot μ) :
    HasOneTwoBlock (ProjGenLinGroup.mk a) ∨ IsConj (ProjGenLinGroup.mk a) jordanProjective := by
  have hμ : μ ≠ 0 := by
    intro heq
    have hev := hroot
    rw [heq, IsRoot.def, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg] at hev
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (GeneralLinearGroup.det_ne_zero a)) hev
  let T := action a
  have hrootT : T.charpoly.IsRoot μ := by
    rwa [show T.charpoly = (a : Mat).charpoly from Matrix.charpoly_toLin' _]
  have hdegree : T.charpoly.natDegree = 3 := T.charpoly_natDegree.trans finrank_V
  let m := T.charpoly.rootMultiplicity μ
  have hpos : 0 < m := (rootMultiplicity_pos T.charpoly_monic.ne_zero).2 hrootT
  have hdvd : (X - C μ) ^ m ∣ T.charpoly := pow_rootMultiplicity_dvd _ _
  have hle := natDegree_le_of_dvd hdvd T.charpoly_monic.ne_zero
  rw [natDegree_pow, natDegree_X_sub_C, mul_one, hdegree] at hle
  by_cases hlt : m < 3
  · exact Or.inl (oneTwoBlock_of_proper_primary a μ hpos hlt)
  have hm : m = 3 := by omega
  have hpure : T.charpoly = (X - C μ) ^ 3 := by
    apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C μ).pow _)
      T.charpoly_monic (by simpa only [hm] using hdvd)
    rw [hdegree, natDegree_pow, natDegree_X_sub_C, mul_one]
  have h₃ : (T - μ • (1 : EndV)) ^ 3 = 0 := by
    have h := T.aeval_self_charpoly
    rw [hpure, map_pow, map_sub, aeval_X, aeval_C, Module.algebraMap_end_eq_smul_id] at h
    exact h
  by_cases h₂ : (T - μ • (1 : EndV)) ^ 2 = 0
  · exact Or.inl (oneTwoBlock_of_square_zero a μ h₂)
  · exact Or.inr (jordanProjective_of_regular_nilpotent a μ hμ h₃ h₂)

/-- The split-spectrum input to the base-centralizer case reduction. -/
theorem split_spectrum_base_case (a : Linear)
    (hroot : ∃ μ : Field64, (a : Matrix (Fin 3) (Fin 3) Field64).charpoly.IsRoot μ) :
    3 ∣ Nat.card (Subgroup.centralizer
      ({(ProjGenLinGroup.mk a : Projective)} : Set Projective)) ∨
      IsConj (ProjGenLinGroup.mk a) jordanProjective := by
  obtain ⟨μ, hμ⟩ := hroot
  rcases split_spectrum_projective_cases a hμ with ⟨a₀₀, a₁₁, a₁₂, a₂₁, a₂₂, ha, hc⟩ | hj
  · exact Or.inl ((card_centralizer_eq_of_isConj hc) ▸
      three_dvd_centralizer_of_one_two_block a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ ha)
  · exact Or.inr hj

end Camina.Counterexample
