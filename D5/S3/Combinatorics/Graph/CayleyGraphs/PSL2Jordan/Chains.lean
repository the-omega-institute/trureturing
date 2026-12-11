/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent zero Jordan chains and rank bounds for the exact source matrices. -/

import D5.S3.LinearAlgebra.Matrix.ZeroJordanChains
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.SourceMatrices
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.NilpotentBlock
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.ProjectiveAction

/-! Independent zero Jordan chains and rank bounds for the exact source matrices. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization
open scoped D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective
open D5.S3.LinearAlgebra.Matrix.ZeroJordanChains
  (finrank_add_matrix_rank_sq_le zero_chain_family_through_injective_intertwiner)

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan

variable (F : Type*) [Field F]

private abbrev chart : Option F ≃ ProjectiveLine F := coordinateEquiv

attribute [local instance] Classical.decEq

/-- The chart action is transported from the pinned PSL₂ action on projective lines. -/
local instance chartAction : MulAction PSL(2, F) (Option F) where
  smul g a := (chart F).symm (g • (chart F) a)
  one_smul a := by
    change (chart F).symm ((1 : PSL(2, F)) • chart F a) = a
    rw [one_smul, Equiv.symm_apply_apply]
  mul_smul g k a := by
    change (chart F).symm ((g * k) • chart F a) =
      (chart F).symm (g • chart F ((chart F).symm (k • chart F a)))
    rw [mul_smul, Equiv.apply_symm_apply]

private theorem coordinateEquiv_smul (g : PSL(2, F)) (a : Option F) :
    (chart F) (g • a) = g • (chart F) a :=
  (chart F).apply_symm_apply _

private theorem upper_chart (t : F) (a : Option F) :
    upper F t • a = a.map (· + t) := by
  apply (chart F).injective
  rw [coordinateEquiv_smul]
  cases a with
  | none => exact upper_smul_none t
  | some a => exact upper_smul_some t a

variable [Fintype F]

private theorem signedKernel_eq_tripleSign (a b c : Option F) :
    signedProjectiveKernel ℂ a b c = (tripleSign ((chart F) a) ((chart F) b) ((chart F) c) : ℂ) := by
  classical
  rw [tripleSign_chart]
  have h (a b : Option F) : chartDet a b = projectiveDet a b := by
    cases a <;> cases b <;> rfl
  simp [signedProjectiveKernel, projectiveTriple, h]

private theorem signedKernel_invariant :
    DiagonalInvariant PSL(2, F) (signedProjectiveKernel ℂ (F := F)) := by
  intro g a b c
  simp only [signedKernel_eq_tripleSign, coordinateEquiv_smul, tripleSign_psl]

private theorem signedKernel_orbits :
    TripleClassTransitive PSL(2, F) (signedProjectiveKernel ℂ (F := F)) := by
  constructor
  · intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, F) ((chart F) a) ((chart F) b)
    exact ⟨g, (chart F).injective ((coordinateEquiv_smul F g a).trans hg)⟩
  · intro a b a' b' hab hab'
    obtain ⟨g, ha, hb⟩ := (MulAction.is_two_pretransitive_iff.mp
      (inferInstance : MulAction.IsMultiplyPretransitive SL(2, F) (ProjectiveLine F) 2))
      ((chart F).injective.ne hab) ((chart F).injective.ne hab')
    exact ⟨(g : PSL(2, F)),
      (chart F).injective ((coordinateEquiv_smul F (g : PSL(2, F)) a).trans ha),
      (chart F).injective ((coordinateEquiv_smul F (g : PSL(2, F)) b).trans hb)⟩
  · intro a b c a' b' c' ⟨hab, hbc, hca⟩ ⟨hab', hbc', hca'⟩ he
    have hsign : tripleSign ((chart F) a) ((chart F) b) ((chart F) c) = tripleSign ((chart F) a') ((chart F) b') ((chart F) c') := by
      simpa only [signedKernel_eq_tripleSign, Int.cast_inj] using he
    obtain ⟨g, ha, hb, hc⟩ := (tripleSign_eq_iff_exists_psl
      ((chart F).injective.ne hab) ((chart F).injective.ne hca.symm) ((chart F).injective.ne hbc)
      ((chart F).injective.ne hab') ((chart F).injective.ne hca'.symm) ((chart F).injective.ne hbc')).mp hsign
    exact ⟨g, (chart F).injective ((coordinateEquiv_smul F g a).trans ha),
      (chart F).injective ((coordinateEquiv_smul F g b).trans hb),
      (chart F).injective ((coordinateEquiv_smul F g c).trans hc)⟩

private def chartPullback :
    ((Option F × Option F) → ℂ) →ₗ[ℂ] (ProjectivePairs F → ℂ) :=
  LinearMap.funLeft ℂ ℂ ((chart F).symm.prodCongr (chart F).symm)

omit [Fintype F] in
private theorem chartPullback_injective : Function.Injective (chartPullback F) :=
  LinearMap.funLeft_injective_of_surjective ℂ ℂ _ ((chart F).symm.prodCongr (chart F).symm).surjective

private theorem chartPullback_intertwines
    (C : Finset (GroupPairs F)) (hC : ∀ p, p ∈ C ↔ p ∈ generators F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    (forward F).comp (chartPullback F) =
      (chartPullback F).comp (sourceRowActionSum ℂ C) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  apply LinearMap.ext
  intro f
  funext p
  change forward F (chartPullback F f) p =
    sourceRowActionSum ℂ C f ((chart F).symm p.1, (chart F).symm p.2)
  rw [forward_apply, sourceRowActionSum_apply]
  have hfin : C = (generators F).toFinset := by
    ext g
    exact (hC g).trans Set.mem_toFinset.symm
  rw [hfin, ← Finset.sum_set_coe
    (f := fun g : GroupPairs F => f (g • ((chart F).symm p.1, (chart F).symm p.2)))]
  apply Finset.sum_congr rfl
  intro g _
  change f ((chart F).symm (g.val.1 • p.1), (chart F).symm (g.val.2 • p.2)) =
    f ((chart F).symm (g.val.1 • (chart F) ((chart F).symm p.1)), (chart F).symm (g.val.2 • (chart F) ((chart F).symm p.2)))
  rw [(chart F).apply_symm_apply, (chart F).apply_symm_apply]

/-- The q-dimensional family of chains for the forward operator on projective pairs. -/
theorem projective_chain_family (hq : Fintype.card F % 4 = 3) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    ∃ J : MeanZero (X := Option F) ℂ →ₗ[ℂ] (ProjectivePairs F → ℂ),
      (forward F).comp ((forward F).comp J) = 0 ∧
        Function.Injective ((forward F).comp J) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let C : Finset (GroupPairs F) := (generators F).toFinset
  have hC (p) : p ∈ C ↔ p ∈ generators F := Set.mem_toFinset
  obtain ⟨tops, hi, hz⟩ := projective_sourceRow_jordan_tops (K := ℂ) hq (upper F 1)
    (upper_chart F 1) C hC (signedKernel_invariant F) (signedKernel_orbits F)
  exact ⟨(chartPullback F).comp tops,
    zero_chain_family_through_injective_intertwiner
      (sourceRowActionSum ℂ C) (forward F) (chartPullback F) tops
      (chartPullback_intertwines F C hC) (chartPullback_injective F) hz hi⟩

theorem chain_parameter_finrank :
    Module.finrank ℂ (MeanZero (X := Option F) ℂ) = Fintype.card F := by
  rw [finrank_meanZero, Fintype.card_option, Nat.add_sub_cancel]

/-- The q-dimensional family of chains for the literal column permutation sum. -/
theorem B_q_chain_family (hq : Fintype.card F % 4 = 3) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    let B := (B_q F).mulVecLin
    ∃ J : MeanZero (X := Option F) ℂ →ₗ[ℂ] (ProjectivePairs F → ℂ),
      B.comp (B.comp J) = 0 ∧ Function.Injective (B.comp J) := by
  let := Fintype.ofFinite (ProjectiveLine F)
  obtain ⟨J, hz, hi⟩ := projective_chain_family F hq
  exact ⟨(swapPullback F).comp J,
    zero_chain_family_through_injective_intertwiner (forward F) (B_q F).mulVecLin
      (swapPullback F) J (column_intertwines_swap F)
      (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ Prod.swap_surjective) hz hi⟩

/-- The rank gap for the literal column permutation sum. -/
theorem B_q_rank_gap (hq : Fintype.card F % 4 = 3) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    Fintype.card F ≤ (B_q F).rank - (B_q F * B_q F).rank := by
  let := Fintype.ofFinite (ProjectiveLine F)
  obtain ⟨J, hz, hi⟩ := B_q_chain_family F hq
  rw [← chain_parameter_finrank F]
  exact Nat.le_sub_of_add_le (finrank_add_matrix_rank_sq_le (B_q F) J
    (LinearMap.congr_fun hz) hi)

/-- The exact Cayley adjacency has a q-dimensional family of zero chains. -/
theorem cayley_chain_family [Fintype (GroupPairs F)] (hq : Fintype.card F % 4 = 3)
    (base : ProjectivePairs F) :
    let A := (adjacencyMatrix (generators F)).mulVecLin
    ∃ J : MeanZero (X := Option F) ℂ →ₗ[ℂ] (GroupPairs F → ℂ),
      A.comp (A.comp J) = 0 ∧ Function.Injective (A.comp J) := by
  let := Fintype.ofFinite (ProjectiveLine F)
  obtain ⟨J, hz, hi⟩ := projective_chain_family F hq
  exact ⟨(orbitPullback F base).comp J, cayley_chain_family_of_tops F base J hz hi⟩

theorem cayley_rank_gap [Fintype (GroupPairs F)] (hq : Fintype.card F % 4 = 3) :
    let A := adjacencyMatrix (generators F)
    Fintype.card F ≤ A.rank - (A * A).rank := by
  let := Fintype.ofFinite (ProjectiveLine F)
  let base : ProjectivePairs F := ((chart F) none, (chart F) none)
  obtain ⟨J, hz, hi⟩ := cayley_chain_family F hq base
  rw [← chain_parameter_finrank F]
  exact Nat.le_sub_of_add_le (finrank_add_matrix_rank_sq_le _ J
    (LinearMap.congr_fun hz) hi)

private theorem cayley_single_chain [Fintype (GroupPairs F)] (hq : Fintype.card F % 4 = 3) :
    let A := adjacencyMatrix (generators F)
    ∃ x : GroupPairs F → ℂ, A.mulVec (A.mulVec x) = 0 ∧ A.mulVec x ≠ 0 := by
  let base : ProjectivePairs F := ((chart F) none, (chart F) none)
  obtain ⟨J, hz, hi⟩ := cayley_chain_family F hq base
  have hdim : 0 < Module.finrank ℂ (MeanZero (X := Option F) ℂ) :=
    (chain_parameter_finrank F).symm ▸ Fintype.card_pos
  let : Nontrivial (MeanZero (X := Option F) ℂ) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨w, hw⟩ := exists_ne (0 : MeanZero (X := Option F) ℂ)
  refine ⟨J w, LinearMap.congr_fun hz w, ?_⟩
  intro h
  apply hw (hi ?_)
  simpa only [LinearMap.comp_apply, map_zero, Matrix.mulVecLin_apply] using h

/-- The exact Cayley adjacency fails the eigenspace-spanning criterion over ℂ. -/
theorem cayley_nondiagonalizable [Fintype (GroupPairs F)] (hq : Fintype.card F % 4 = 3) :
    let A : Module.End ℂ (GroupPairs F → ℂ) := (adjacencyMatrix (generators F)).mulVecLin
    (⨆ μ : ℂ, A.eigenspace μ) ≠ ⊤ := by
  obtain ⟨x, hz, hn⟩ := cayley_single_chain F hq
  exact cayley_nondiagonalizable_of_chain F x hz hn

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
