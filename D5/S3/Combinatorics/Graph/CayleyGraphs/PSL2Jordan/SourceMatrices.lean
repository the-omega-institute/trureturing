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
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.LinearAlgebra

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

end Connection

section ColumnVectors

variable {G X R : Type*} [Group G] [MulAction G X] [Fintype X] [CommSemiring R]

theorem correlation_inv (K L : X → X → X → R) (a b d : G) :
    correlation K L a⁻¹ b⁻¹ d⁻¹ = correlation L K a b d := by
  let ea : X ≃ X := MulAction.toPerm a
  let eb : X ≃ X := MulAction.toPerm b
  let ed : X ≃ X := MulAction.toPerm d
  symm
  unfold correlation
  apply Fintype.sum_equiv (ea.prodCongr (eb.prodCongr ed))
  intro p
  change L p.1 p.2.1 p.2.2 * K (a • p.1) (b • p.2.1) (d • p.2.2) =
    K (a • p.1) (b • p.2.1) (d • p.2.2) *
      L (a⁻¹ • (a • p.1)) (b⁻¹ • (b • p.2.1)) (d⁻¹ • (d • p.2.2))
  simp only [inv_smul_smul, mul_comm]

theorem connection_sum_inv_eq (K L : X → X → X → R)
    (hKc : Cyclic K) (hLc : Cyclic L)
    (hKi : DiagonalInvariant G K) (hLi : DiagonalInvariant G L)
    (h : G) [Fintype (connection h)] :
    (∑ p : X × X × X, K p.1 p.2.1 p.2.2 *
      (∑ c : connection h, L (c.val.1⁻¹ • p.1) (c.val.2⁻¹ • p.2.1) p.2.2)) =
      (Fintype.card (connection h) : R) * correlation L K h h⁻¹ 1 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c : connection h, correlation K L c.val.1⁻¹ c.val.2⁻¹ ((1 : G)⁻¹) := by
      simp only [correlation, inv_one, one_smul]
    _ = ∑ _c : connection h, correlation L K h h⁻¹ 1 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [correlation_inv]
      exact correlation_of_mem_connection L K hLc hKc hLi hKi c.property
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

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
    ∑ p : connection h, F (p.val.1 • a) (p.val.2 • b) c =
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

private theorem adjacency_apply [Finite F] [Fintype (GroupPairs F)]
    (f : GroupPairs F → ℂ) (u : GroupPairs F) :
    letI := Fintype.ofFinite (generators F)
    (adjacencyMatrix (generators F)).mulVec f u = ∑ c : generators F, f (c.val * u) := by
  classical
  let := Fintype.ofFinite (generators F)
  let C := generators F
  calc
    _ = ∑ v : GroupPairs F, if arc C u v then f v else 0 := by
      simp [Matrix.mulVec, dotProduct, adjacencyMatrix, C, ite_mul]
    _ = ∑ c : GroupPairs F, if c ∈ C then f (c * u) else 0 := by
      symm
      refine Fintype.sum_equiv (Equiv.mulRight u) _ _ ?_
      intro c
      simp [arc, mul_assoc]
    _ = ∑ c ∈ C.toFinset, f (c * u) := by
      rw [show C.toFinset = Finset.univ.filter (· ∈ C) by ext c; simp, Finset.sum_filter]
    _ = _ := (Finset.sum_set_coe (f := fun c => f (c * u)) C).symm

theorem orbitPullback_intertwines [Finite F] [Fintype (GroupPairs F)] (base : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    (adjacencyMatrix (generators F)).mulVecLin.comp (orbitPullback F base) =
      (orbitPullback F base).comp (forward F) := by
  let := Fintype.ofFinite (ProjectiveLine F)
  apply LinearMap.ext
  intro f
  funext u
  change (adjacencyMatrix (generators F)).mulVec (orbitPullback F base f) u =
    forward F f (u.1 • base.1, u.2 • base.2)
  rw [adjacency_apply, forward_apply]
  apply Finset.sum_congr rfl
  intro c _
  change f ((c.val.1 * u.1) • base.1, (c.val.2 * u.2) • base.2) = _
  rw [mul_smul, mul_smul]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem B_q_rank_gap_of_tops [Finite F] :
    letI := Fintype.ofFinite (ProjectiveLine F)
    ∀ (tops : W →ₗ[ℂ] (ProjectivePairs F → ℂ)),
      (forward F).comp ((forward F).comp tops) = 0 →
      Function.Injective ((forward F).comp tops) →
      Module.finrank ℂ W ≤ (B_q F).rank - (B_q F * B_q F).rank := by
  let := Fintype.ofFinite (ProjectiveLine F)
  intro tops hzero hinj
  have h := D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels.finrank_add_matrix_rank_sq_le (B_q F).transpose tops
    (LinearMap.congr_fun hzero) hinj
  rw [← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose] at h
  exact Nat.le_sub_of_add_le h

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

theorem cayley_rank_gap_of_tops [Finite F] [Fintype (GroupPairs F)] (base : ProjectivePairs F) :
    letI := Fintype.ofFinite (ProjectiveLine F)
    ∀ (tops : W →ₗ[ℂ] (ProjectivePairs F → ℂ)),
      (forward F).comp ((forward F).comp tops) = 0 →
      Function.Injective ((forward F).comp tops) →
      let A := adjacencyMatrix (generators F)
      Module.finrank ℂ W ≤ A.rank - (A * A).rank := by
  let := Fintype.ofFinite (ProjectiveLine F)
  intro tops hzero hinj
  obtain ⟨hz, hi⟩ := cayley_chain_family_of_tops F base tops hzero hinj
  exact Nat.le_sub_of_add_le (D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels.finrank_add_matrix_rank_sq_le
    (adjacencyMatrix (generators F)) ((orbitPullback F base).comp tops)
    (LinearMap.congr_fun hz) hi)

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
