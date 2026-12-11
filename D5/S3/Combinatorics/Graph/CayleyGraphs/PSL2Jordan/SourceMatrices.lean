/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal Kronecker sum and its relation to the directed Cayley adjacency. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.LinearAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The literal Kronecker sum and its relation to the directed Cayley adjacency. -/

set_option autoImplicit false

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection

open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

section Connection

variable {G : Type*} [Group G]

private theorem connection_inv_mem {h : G} (hinv : IsConj h h⁻¹) {c : G × G}
    (hc : c ∈ connection h) : c⁻¹ ∈ connection h := by
  obtain ⟨x, hx, rfl | rfl | rfl⟩ := hc
  all_goals
    have hxinv : IsConj h x⁻¹ := by
      obtain ⟨g, hg⟩ := isConj_iff.mp hx
      exact hinv.trans (isConj_iff.mpr ⟨g, by rw [← conj_inv, hg]⟩)
    refine ⟨x⁻¹, hxinv, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Prod.ext rfl (inv_pow x 2).symm))
  · exact Or.inr (Or.inr (Prod.ext
      (by change ((x ^ 2)⁻¹)⁻¹ = ((x⁻¹) ^ 2)⁻¹; rw [inv_pow])
      rfl))

theorem connection_inv_iff {h : G} (hinv : IsConj h h⁻¹) (c : G × G) :
    c⁻¹ ∈ connection h ↔ c ∈ connection h :=
  ⟨fun hc => by simpa only [inv_inv] using connection_inv_mem hinv hc,
    connection_inv_mem hinv⟩


/-- Swapping the coordinates of an inverse preserves all three connection families. -/
private def swapInverseConnection (h : G) : connection h ≃ connection h := by
  let mapPair : G × G → G × G := fun p => (p.2⁻¹, p.1⁻¹)
  have preserves (p : connection h) : mapPair p.val ∈ connection h := by
    obtain ⟨p, x, hx, rfl | rfl | rfl⟩ := p
    · exact ⟨x, hx, Or.inl (by simp [mapPair])⟩
    · exact ⟨x, hx, Or.inr (Or.inr rfl)⟩
    · exact ⟨x, hx, Or.inr (Or.inl (by simp [mapPair]))⟩
  refine {
    toFun := fun p => ⟨mapPair p.val, preserves p⟩
    invFun := fun p => ⟨mapPair p.val, preserves p⟩
    left_inv := ?_
    right_inv := ?_ } <;>
    intro p <;> exact Subtype.ext (by simp [mapPair])

end Connection

section ColumnVectors

variable {G X R : Type*} [Group G] [MulAction G X] [Fintype X] [CommSemiring R]

variable [DecidableEq X]

/-- The standard permutation representation sends the basis vector at x to the one at g • x. -/
abbrev actionMatrix (g : G) : Matrix X X R :=
  Matrix.permMatrixHom (MulAction.toPerm g)

private theorem actionMatrix_apply (g : G) (i j : X) :
    (actionMatrix g : Matrix X X R) i j = if j = g⁻¹ • i then 1 else 0 := by
  simp only [actionMatrix, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff]
  change (if g⁻¹ • i = j then (1 : R) else 0) = _
  simp only [eq_comm (a := g⁻¹ • i) (b := j)]

theorem kronecker_actionMatrix_mulVec (a b : G) (f : X × X → R) (p : X × X) :
    (Matrix.kronecker (actionMatrix a : Matrix X X R) (actionMatrix b)).mulVec f p =
      f (a⁻¹ • p.1, b⁻¹ • p.2) := by
  classical
  obtain ⟨x, y⟩ := p
  change (∑ q : X × X,
    Matrix.kronecker (actionMatrix a : Matrix X X R) (actionMatrix b) (x, y) q * f q) = _
  calc
    _ = ∑ q : X × X, if q = (a⁻¹ • x, b⁻¹ • y) then f q else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      obtain ⟨i, j⟩ := q
      change (actionMatrix a : Matrix X X R) x i * actionMatrix b y j * f (i, j) = _
      rw [actionMatrix_apply, actionMatrix_apply]
      simp only [ite_mul, zero_mul, one_mul, ← ite_and, Prod.mk.injEq]
    _ = _ := by simp

end ColumnVectors

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection

set_option autoImplicit false

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection

open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

section ColumnVectors

variable {G X R : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [CommSemiring R]

private theorem actionMatrix_transpose (g : G) :
    (actionMatrix g : Matrix X X R).transpose = actionMatrix g⁻¹ := by
  change ((MulAction.toPerm g)⁻¹.permMatrix R).transpose = (MulAction.toPerm g⁻¹)⁻¹.permMatrix R
  simp only [Matrix.transpose_permMatrix, ← MulAction.toPermHom_apply G X, map_inv, inv_inv]

private theorem kronecker_actionMatrix_transpose (g k : G) :
    (Matrix.kronecker (actionMatrix g : Matrix X X R) (actionMatrix k : Matrix X X R)).transpose =
      Matrix.kronecker (actionMatrix g⁻¹ : Matrix X X R) (actionMatrix k⁻¹) := by
  simp only [Matrix.kronecker, ← Matrix.kroneckerMap_transpose, actionMatrix_transpose]

/-- On each third-coordinate slice, the source-row sum is the transpose of the
standard column permutation sum. -/
private theorem sourceRowConnection_eq_transpose_mulVec (h : G) [Fintype (connection h)]
    (F : X → X → X → R) (a b c : X) :
    (∑ p : connection h, F (p.val.1 • a) (p.val.2 • b) c) =
      (∑ p : connection h, Matrix.kronecker
        (actionMatrix p.val.1 : Matrix X X R) (actionMatrix p.val.2)).transpose.mulVec
        (fun q => F q.1 q.2 c) (a, b) := by
  simp only [Matrix.transpose_sum, kronecker_actionMatrix_transpose, Matrix.sum_mulVec,
    Finset.sum_apply, kronecker_actionMatrix_mulVec, inv_inv]

end ColumnVectors

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection

set_option autoImplicit false

noncomputable section

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan

variable (F : Type*) [Field F]

abbrev ProjectiveLine := ℙ F (Fin 2 → F)
abbrev ProjectivePairs := ProjectiveLine F × ProjectiveLine F
abbrev GroupPairs := PSL(2, F) × PSL(2, F)

/-- The literal sum in the column permutation representation over the paper's
set of generators. In particular the sum counts each distinct generator once. -/
noncomputable def B_q [Finite F] : Matrix (ProjectivePairs F) (ProjectivePairs F) ℂ := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  exact ∑ c : generators F, Matrix.kronecker
    (((MulAction.toPerm c.val.1 : Equiv.Perm (ProjectiveLine F))⁻¹).permMatrix ℂ)
    (((MulAction.toPerm c.val.2 : Equiv.Perm (ProjectiveLine F))⁻¹).permMatrix ℂ)

/-- The source-row endomorphism on projective pairs. -/
noncomputable def forward [Finite F] [Fintype (ProjectivePairs F)] :
    Module.End ℂ (ProjectivePairs F → ℂ) :=
  (B_q F).transpose.mulVecLin

theorem forward_apply [Finite F] (f : ProjectivePairs F → ℂ) (p : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    letI := Fintype.ofFinite (generators F)
    forward F f p = ∑ c : generators F, f (c.val.1 • p.1, c.val.2 • p.2) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  obtain ⟨a, b⟩ := p
  exact (sourceRowConnection_eq_transpose_mulVec (upper F 1)
    (fun x y (_ : ProjectiveLine F) => f (x, y)) a b a).symm

/-- In the column convention a generator acts by inverse pullback on functions. -/
theorem B_q_mulVec [Finite F] (f : ProjectivePairs F → ℂ) (p : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    letI := Fintype.ofFinite (generators F)
    (B_q F).mulVec f p = ∑ c : generators F, f (c.val.1⁻¹ • p.1, c.val.2⁻¹ • p.2) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  simp only [B_q, Matrix.sum_mulVec, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => kronecker_actionMatrix_mulVec c.val.1 c.val.2 f p

/-- Pullback by coordinate swap conjugates the two projective action conventions. -/
def swapPullback :
    (ProjectivePairs F → ℂ) →ₗ[ℂ] (ProjectivePairs F → ℂ) :=
  LinearMap.funLeft ℂ ℂ Prod.swap

theorem column_intertwines_swap [Finite F] :
    letI := Fintype.ofFinite (ProjectiveLine F)
    (B_q F).mulVecLin.comp (swapPullback F) = (swapPullback F).comp (forward F) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  apply LinearMap.ext
  intro f
  funext p
  change (B_q F).mulVec (swapPullback F f) p = forward F f p.swap
  rw [B_q_mulVec, forward_apply]
  exact Fintype.sum_equiv (Connection.swapInverseConnection (upper F 1)) _ _
    (fun c => by simp [swapPullback, swapInverseConnection])

/-- Evaluation along the componentwise projective orbit of a base pair. -/
def orbitPullback (base : ProjectivePairs F) :
    (ProjectivePairs F → ℂ) →ₗ[ℂ] (GroupPairs F → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun u : GroupPairs F => (u.1 • base.1, u.2 • base.2))

private theorem orbitPullback_injective (base : ProjectivePairs F) :
    Function.Injective (orbitPullback F base) := by
  apply LinearMap.funLeft_injective_of_surjective
  intro p
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, F) base.1 p.1
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq PSL(2, F) base.2 p.2
  exact ⟨(g, k), Prod.ext hg hk⟩

theorem orbitPullback_intertwines [Finite F] [Fintype (GroupPairs F)] (base : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    (adjacencyMatrix (generators F)).mulVecLin.comp (orbitPullback F base) =
      (orbitPullback F base).comp (forward F) := by
  classical
  let := Fintype.ofFinite (ProjectiveLine F)
  let := Fintype.ofFinite (generators F)
  apply LinearMap.ext
  intro f
  funext u
  change (adjacencyMatrix (generators F)).mulVec (orbitPullback F base f) u =
    forward F f (u.1 • base.1, u.2 • base.2)
  rw [forward_apply, Finset.sum_set_coe (f := fun c : GroupPairs F =>
    f (c.1 • (u.1 • base.1), c.2 • (u.2 • base.2)))]
  calc
    _ = ∑ v, if arc (generators F) u v then orbitPullback F base f v else 0 := by
      simp [Matrix.mulVec, dotProduct, adjacencyMatrix, ite_mul]
    _ = ∑ c, if c ∈ generators F then orbitPullback F base f (c * u) else 0 := by
      refine (Fintype.sum_equiv (Equiv.mulRight u) _ _ ?_).symm
      intro c
      change (if c ∈ generators F then orbitPullback F base f (c * u) else 0) =
        (if (c * u) * u⁻¹ ∈ generators F then orbitPullback F base f (c * u) else 0)
      rw [mul_inv_cancel_right]
    _ = _ := by
      have hC : (generators F).toFinset = Finset.univ.filter (· ∈ generators F) := by
        ext c
        simp
      rw [← Finset.sum_filter, ← hC]
      apply Finset.sum_congr rfl
      intro c _
      change f ((c.1 * u.1) • base.1, (c.2 * u.2) • base.2) = _
      rw [mul_smul, mul_smul]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem cayley_chain_family_of_tops [Finite F] [Fintype (GroupPairs F)] (base : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    ∀ (tops : W →ₗ[ℂ] (ProjectivePairs F → ℂ)),
      (forward F).comp ((forward F).comp tops) = 0 →
      Function.Injective ((forward F).comp tops) →
      let A := (adjacencyMatrix (generators F)).mulVecLin
      let J := (orbitPullback F base).comp tops
      A.comp (A.comp J) = 0 ∧ Function.Injective (A.comp J) := by
  let := Fintype.ofFinite (ProjectiveLine F)
  intro tops hzero hinj
  exact D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels.zero_chain_family_through_injective_intertwiner (forward F)
    (adjacencyMatrix (generators F)).mulVecLin (orbitPullback F base) tops
    (orbitPullback_intertwines F base) (orbitPullback_injective F base) hzero hinj

private theorem not_eigenspaces_span_of_chain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (x : V) (hz : T (T x) = 0) (hn : T x ≠ 0) :
    (⨆ μ : ℂ, T.eigenspace μ) ≠ ⊤ := by
  intro ht
  have hle : T.range ≤ ⨆ (μ : ℂ) (_ : μ ≠ 0), T.eigenspace μ := by
    rw [← Submodule.map_top, ← ht, Submodule.map_iSup]
    apply iSup_le
    intro μ
    rintro _ ⟨v, hv, rfl⟩
    by_cases hμ : μ = 0
    · simp only [Module.End.mem_eigenspace_iff.mp hv, hμ, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem μ
        (Submodule.mem_iSup_of_mem hμ
          (by rw [Module.End.mem_eigenspace_iff.mp hv]; exact Submodule.smul_mem _ _ hv))
  have hd := (iSupIndep_def.mp T.eigenspaces_iSupIndep) (0 : ℂ)
  have he : T x ∈ T.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by simpa using hz)
  have hr : T x ∈ ⨆ (μ : ℂ) (_ : μ ≠ 0), T.eigenspace μ := hle ⟨x, rfl⟩
  exact hn (by
    have hx : T x ∈ T.eigenspace 0 ⊓ (⨆ (μ : ℂ) (_ : μ ≠ 0), T.eigenspace μ) := ⟨he, hr⟩
    rwa [hd.eq_bot, Submodule.mem_bot] at hx)

theorem cayley_nondiagonalizable_of_chain [Fintype (GroupPairs F)]
    (x : GroupPairs F → ℂ)
    (hz : (adjacencyMatrix (generators F)).mulVec ((adjacencyMatrix (generators F)).mulVec x) = 0)
    (hn : (adjacencyMatrix (generators F)).mulVec x ≠ 0) :
    (⨆ μ : ℂ, Module.End.eigenspace (adjacencyMatrix (generators F)).mulVecLin μ) ≠ ⊤ :=
  not_eigenspaces_span_of_chain _ x hz hn

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
