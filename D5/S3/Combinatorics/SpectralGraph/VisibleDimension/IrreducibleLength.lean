/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The visible dimensions for a transitive group fill the interval up to its length. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Length
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

/-!
# The visible dimensions that a symmetry group admits

Let a group `G` act on a finite set `Y`.  The number `ℓ(G,Y)` is the length of `ℝ^Y` as a
representation of `G`, that is, the number of summands in a decomposition into irreducible real
representations.

The eigenspaces of an invariant symmetric matrix are subrepresentations, so there are at most
`ℓ(G,Y)` of them.  Conversely, the orthogonal projections to the members of a composition series add
up to an invariant symmetric matrix with `ℓ(G,Y)` eigenvalues, and a polynomial in that matrix
merges as many eigenvalues as desired.  For a transitive action the visible dimensions of the
invariant symmetric matrices are therefore the numbers `1, …, ℓ(G,Y)`.

For an action that need not be transitive and an invariant matrix that need not be symmetric, the
vectors `K ^ j δ_y` are constant on the orbits of the stabiliser of `y`, which bounds the visible
dimension of `y` by the number of these orbits.
-/

set_option autoImplicit false

open scoped Matrix InnerProductSpace
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

open SpectralDecomposition

open private mem_spectrum_iff finite_spectrum isSymm_toLin sum_proj aeval_proj toPerm_mem permOp_mem
  permOp_apply' permOp_δ permOp_permOp_inv proj_permOp sum_mult from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

/-- The coordinate vector of a vertex. -/
local notation "δ" x:max => EuclideanSpace.single x (1 : ℝ)

section Matrices

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The matrix of an operator on `ℝ^X`. -/
private noncomputable def opMatrix (T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X)
    : Matrix X X ℝ :=
  Matrix.of fun x y => T (δ y) x

private theorem toEuclideanLin_opMatrix (T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X) :
    Matrix.toEuclideanLin (opMatrix T) = T := by
  refine LinearMap.ext fun f => ?_
  have h : f = ∑ y, f y • δ y := by
    ext x
    simp [Pi.single_apply]
  ext x
  conv_rhs => rw [h, map_sum]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct, opMatrix, mul_comm]

private theorem inner_δ (f : EuclideanSpace ℝ X) (x : X) : ⟪δ x, f⟫_ℝ = f x := by
  rw [EuclideanSpace.inner_single_left]; simp

private theorem opMatrix_isSymm {T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X}
    (hT : T.IsSymmetric) :
    (opMatrix T).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, opMatrix, Matrix.of_apply]
  rw [← inner_δ, ← inner_δ, ← hT, real_inner_comm]

private theorem mem_autGroup_opMatrix {T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X}
    {σ : Equiv.Perm X} (h : ∀ v, T (permOp σ v) = permOp σ (T v)) :
    σ ∈ autGroup (opMatrix T) := by
  intro x y
  simp only [opMatrix, Matrix.of_apply]
  rw [← permOp_δ, h, permOp_apply']

/-- Every smaller positive number of distinct eigenvalues is attained by a symmetric matrix with at
least the same automorphisms (a polynomial in the given matrix). -/
private theorem exists_card_spectrum_eq {K : Matrix X X ℝ} (hK : K.IsSymm) {k : ℕ} (hk : 0 < k)
    (hk' : k ≤ (spectrum ℝ K).ncard) :
    ∃ K' : Matrix X X ℝ, K'.IsSymm ∧ autGroup K ≤ autGroup K' ∧ (spectrum ℝ K').ncard = k := by
  classical
  set S := (finite_spectrum K).toFinset
  have hS : k ≤ S.card := by rwa [← Set.ncard_eq_toFinset_card _ (finite_spectrum K)]
  set e := S.equivFin
  -- merge all eigenvalues of index `≥ k - 1`
  let φ : ℝ → ℝ := fun μ => if h : μ ∈ S then ((min (e ⟨μ, h⟩ : ℕ) (k - 1) : ℕ) : ℝ) else 0
  let p : Polynomial ℝ := Lagrange.interpolate S id φ
  have hp : ∀ μ ∈ S, p.eval μ = φ μ := fun μ hμ =>
    Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _) hμ
  set T := Polynomial.aeval (Matrix.toEuclideanLin K) p with hT
  have hTv : ∀ v, T v = ∑ μ ∈ S, φ μ • (eigSpace K μ).starProjection v := by
    intro v
    rw [hT, aeval_proj hK]
    exact Finset.sum_congr rfl fun μ hμ => by rw [hp μ hμ]
  have hTe : ∀ μ ∈ S, ∀ v ∈ eigSpace K μ, T v = φ μ • v := by
    intro μ hμ v hv
    rw [hTv, Finset.sum_eq_single μ]
    · rw [Submodule.starProjection_eq_self_iff.2 hv]
    · intro ν _ hne
      have : (eigSpace K ν).starProjection v = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff]
        intro w hw
        exact (isSymm_toLin hK).orthogonalFamily_eigenspaces hne ⟨w, hw⟩ ⟨v, hv⟩
      rw [this, smul_zero]
    · intro h; exact absurd hμ h
  have hTs : T.IsSymmetric := by
    intro v w
    rw [hTv, hTv, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [inner_smul_left, inner_smul_right, Submodule.inner_starProjection_left_eq_right]
    simp
  refine ⟨opMatrix T, opMatrix_isSymm hTs, ?_, ?_⟩
  · intro σ hσ
    refine mem_autGroup_opMatrix fun v => ?_
    rw [hTv, hTv, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [proj_permOp hσ, map_smul]
  · have hspec : spectrum ℝ (opMatrix T) = φ '' S := by
      ext ν
      rw [mem_spectrum_iff, eigSpace, toEuclideanLin_opMatrix]
      constructor
      · intro h
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        rw [End.mem_eigenspace_iff] at hv
        obtain ⟨μ, hμ, hμ0⟩ : ∃ μ ∈ S, (eigSpace K μ).starProjection v ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hv0
          rw [← sum_proj hK v]
          exact Finset.sum_eq_zero hcon
        refine ⟨μ, hμ, ?_⟩
        have h1 : ⟪T v, (eigSpace K μ).starProjection v⟫_ℝ
            = φ μ * ⟪v, (eigSpace K μ).starProjection v⟫_ℝ := by
          rw [hTs, hTe μ hμ _ (Submodule.starProjection_apply_mem _ _), inner_smul_right]
        rw [hv, inner_smul_left] at h1
        have h2 : ⟪v, (eigSpace K μ).starProjection v⟫_ℝ ≠ 0 := by
          have := Submodule.re_inner_starProjection_eq_normSq (𝕜 := ℝ) (eigSpace K μ) v
          rw [real_inner_comm]
          have h3 : ⟪(eigSpace K μ).starProjection v, v⟫_ℝ
            = ‖(eigSpace K μ).starProjection v‖ ^ 2 := by simpa using this
          rw [h3]; positivity
        exact (mul_right_cancel₀ h2 (by simpa using h1)).symm
      · rintro ⟨μ, hμ, rfl⟩
        have hb : eigSpace K μ ≠ ⊥ := mem_spectrum_iff.1 (by simpa [S] using hμ)
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
        intro h
        apply hv0
        rw [← Submodule.mem_bot ℝ, ← h, End.mem_eigenspace_iff]
        exact hTe μ hμ v hv
    have him : φ '' S = (fun n : ℕ => (n : ℝ)) '' (Finset.range k : Set ℕ) := by
      ext ν
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        have hμ' : μ ∈ S := hμ
        refine ⟨min (e ⟨μ, hμ'⟩ : ℕ) (k - 1), ?_, ?_⟩
        · simp only [Finset.coe_range, Set.mem_Iio]; omega
        · simp only [φ, dite_eq_left hμ']
      · rintro ⟨n, hn, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hn
        have hn' : n < S.card := by omega
        refine ⟨e.symm ⟨n, hn'⟩, (e.symm ⟨n, hn'⟩).2, ?_⟩
        have h1 : ((e.symm ⟨n, hn'⟩ : S) : ℝ) ∈ S := (e.symm ⟨n, hn'⟩).2
        simp only [φ, dite_eq_left h1, Subtype.coe_eta, Equiv.apply_symm_apply]
        congr 1
        omega
    rw [hspec, him, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      Finset.card_range]

end Matrices

section Range

open scoped MonoidAlgebra

variable (G : Type*) [Group G] (Y : Type*) [Fintype Y] [MulAction G Y]

/-- The permutation representation of `G` on `ℝ^Y`: `(g f)(y) = f (g⁻¹ y)`. -/
noncomputable def permRep : Representation ℝ G (EuclideanSpace ℝ Y) where
  toFun g := (permOp (MulAction.toPerm g)).toLinearEquiv.toLinearMap
  map_one' := by
    ext v y
    change v ((MulAction.toPerm (1 : G) : Equiv.Perm Y).symm y) = v y
    simp
  map_mul' a b := by
    ext v y
    change v ((MulAction.toPerm (a * b) : Equiv.Perm Y).symm y)
      = v ((MulAction.toPerm b : Equiv.Perm Y).symm ((MulAction.toPerm a : Equiv.Perm Y).symm y))
    simp [mul_smul]

private theorem permRep_apply (g : G) (v : EuclideanSpace ℝ Y) :
    permRep G Y g v = permOp (MulAction.toPerm g) v := rfl

/-- `ℓ(G,Y)`: the length of `ℝ^Y` as a `G`-module, that is, the number of irreducible summands in
any decomposition of `ℝ^Y` into irreducible real representations
(`irreducible_decomposition`). -/
noncomputable def irrLength : ℕ :=
  (Module.length ℝ[G] (permRep G Y).asModule).toNat

private theorem isNoetherian_asModule : IsNoetherian ℝ[G] (permRep G Y).asModule := by
  have h2 : IsNoetherian ℝ (permRep G Y).asModule := inferInstance
  exact isNoetherian_of_tower ℝ h2

private theorem length_ne_top : Module.length ℝ[G] (permRep G Y).asModule ≠ ⊤ := by
  have h1 : IsArtinian ℝ (permRep G Y).asModule := inferInstance
  have : IsArtinian ℝ[G] (permRep G Y).asModule := isArtinian_of_tower ℝ h1
  have := isNoetherian_asModule G Y
  exact Module.length_ne_top

private theorem coe_irrLength :
    (irrLength G Y : ℕ∞) = Module.length ℝ[G] (permRep G Y).asModule :=
  ENat.natCast_toNat (length_ne_top G Y)

variable {G Y}

private theorem length_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Subrepresentation (permRep G Y))
    (hU : DirectSum.IsInternal fun i => (U i).toSubmodule) :
    (irrLength G Y : ℕ∞) = ∑ i, Module.length ℝ[G] (U i).asSubmodule := by
  have h : DirectSum.IsInternal fun i => (U i).asSubmodule := hU
  rw [coe_irrLength, ← Module.length_pi_of_fintype]
  exact ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (U i).asSubmodule) h).symm.trans
    (DirectSum.linearEquivFunOnFintype ℝ[G] ι _)).length_eq

/-- The `G`-module of a subrepresentation is the corresponding submodule. -/
private noncomputable def subrepEquiv {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {ρ : Representation k G E} (U : Subrepresentation ρ) :
    U.toRepresentation.asModule ≃ₗ[k[G]] U.asSubmodule where
  toFun v := ⟨v.1, v.2⟩
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    induction c using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul]; simp only [map_zero, zero_smul]; rfl
    | add a b ha hb =>
      rw [add_smul, RingHom.id_apply, add_smul]
      exact congrArg₂ (· + ·) ha hb
    | single g a =>
      rw [Representation.single_smul]
      apply Subtype.ext
      rw [RingHom.id_apply, Submodule.coe_smul]
      exact (Representation.single_smul ρ a g _).symm

private theorem isIrreducible_iff_isAtom {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {ρ : Representation k G E} (U : Subrepresentation ρ) :
    U.toRepresentation.IsIrreducible ↔ IsAtom U := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule, (subrepEquiv U).isSimpleModule_iff,
    isSimpleModule_iff_isAtom]
  exact OrderIso.isAtom_iff Subrepresentation.subrepresentationSubmoduleOrderIso U

/-- Any decomposition of `ℝ^Y` into irreducible real representations has `ℓ(G,Y)` summands. -/
private theorem card_eq_irrLength {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Subrepresentation (permRep G Y))
    (hU : DirectSum.IsInternal fun i => (U i).toSubmodule)
    (hirr : ∀ i, (U i).toRepresentation.IsIrreducible) :
    Fintype.card ι = irrLength G Y := by
  have h : ∀ i, Module.length ℝ[G] (U i).asSubmodule = 1 := by
    intro i
    rw [Module.length_eq_one_iff, ← (subrepEquiv (U i)).isSimpleModule_iff]
    exact (Representation.irreducible_iff_isSimpleModule_asModule _).1 (hirr i)
  have := length_eq_sum U hU
  simp_rw [h] at this
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm

/-- **The length `ℓ(G,Y)`.**  `ℝ^Y` is a direct sum of `ℓ(G,Y)` irreducible real representations,
and every decomposition of `ℝ^Y` into irreducible real representations has `ℓ(G,Y)` summands. -/
theorem irreducible_decomposition :
    (∃ U : Fin (irrLength G Y) → Subrepresentation (permRep G Y),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) ∧
      ∀ i, (U i).toRepresentation.IsIrreducible) ∧
    ∀ {ι : Type*} [DecidableEq ι] (U : ι → Subrepresentation (permRep G Y)),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) →
      (∀ i, (U i).toRepresentation.IsIrreducible) → Finite ι ∧ Nat.card ι = irrLength G Y := by
  classical
  refine ⟨?_, fun {ι} _ U hU hirr => ?_⟩
  rotate_left
  · have : Finite ι := WellFoundedGT.finite_of_iSupIndep
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hU).1 fun i h =>
        ((isIrreducible_iff_isAtom _).1 (hirr i)).1 (Subrepresentation.toSubmodule_injective h)
    have : Fintype ι := Fintype.ofFinite ι
    exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card, card_eq_irrLength U hU hirr]⟩
  have hss : IsSemisimpleModule ℝ[G] (permRep G Y).asModule := by
    refine { exists_isCompl := fun N => ?_ }
    let W : Submodule ℝ (EuclideanSpace ℝ Y) := (Subrepresentation.ofSubmodule' N).toSubmodule
    have hW : ∀ v, v ∈ W ↔ v ∈ N := fun v => Iff.rfl
    let W' : Subrepresentation (permRep G Y) := ⟨Wᗮ, fun g v hv => by
      rw [Submodule.mem_orthogonal'] at hv ⊢
      intro w hw
      have hinv : (MulAction.toPerm g : Equiv.Perm Y)⁻¹ = MulAction.toPerm g⁻¹ :=
        (MonoidHom.map_inv (MulAction.toPermHom G Y) g).symm
      rw [permRep_apply, ← permOp_permOp_inv (MulAction.toPerm g) w,
        LinearIsometryEquiv.inner_map_map, hinv]
      exact hv _ ((Subrepresentation.ofSubmodule' N).apply_mem_toSubmodule g⁻¹ hw)⟩
    refine ⟨W'.asSubmodule, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv hv'
      exact (Submodule.disjoint_def.1 (Submodule.isCompl_orthogonal W).disjoint) v hv hv'
    · rw [codisjoint_iff_le_sup]
      intro v _
      have key : ∀ w : EuclideanSpace ℝ Y, ∃ a ∈ W, ∃ b ∈ Wᗮ, a + b = w := fun w =>
        Submodule.mem_sup.1 (by rw [(Submodule.isCompl_orthogonal W).sup_eq_top]; trivial)
      obtain ⟨a, ha, b, hb, hab⟩ := key v
      exact Submodule.mem_sup.2 ⟨a, ha, b, hb, hab⟩
  have hnoeth : IsNoetherian ℝ[G] (permRep G Y).asModule := isNoetherian_asModule G Y
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top ℝ[G] (permRep G Y).asModule
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hs1
  have : Fintype s := hfin.fintype
  let U : s → Subrepresentation (permRep G Y) := fun m => Subrepresentation.ofSubmodule' m.1
  have hint : DirectSum.IsInternal fun m : s => (U m).toSubmodule := by
    have : DirectSum.IsInternal fun m : s => (m : Submodule ℝ[G] (permRep G Y).asModule) := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      exact ⟨(sSupIndep_iff s).1 hs1, by rw [← sSup_eq_iSup', hs2]⟩
    exact this
  have hirr : ∀ m, (U m).toRepresentation.IsIrreducible := by
    intro m
    have h1 : IsSimpleModule ℝ[G] (U m).asSubmodule := hs3 m.1 m.2
    exact (Representation.irreducible_iff_isSimpleModule_asModule _).2
      ((subrepEquiv (U m)).isSimpleModule_iff.2 h1)
  have hcard := card_eq_irrLength U hint hirr
  let e : Fin (irrLength G Y) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => U (e i), ?_, fun i => hirr _⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
  exact ⟨hint.1.comp e.injective, by rw [← hint.2]; exact e.iSup_comp (g :=
      fun m => (U m).toSubmodule)⟩

variable [DecidableEq Y]

private theorem card_spectrum_le_irrLength {K : Matrix Y Y ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) :
    (spectrum ℝ K).ncard ≤ irrLength G Y := by
  classical
  let S := {μ // μ ∈ (finite_spectrum K).toFinset}
  let U : S → Subrepresentation (permRep G Y) := fun μ =>
    ⟨eigSpace K μ, fun g v hv => permOp_mem (toPerm_mem hG g) hv⟩
  have hint : DirectSum.IsInternal fun μ : S => (U μ).toSubmodule := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(End.eigenspaces_iSupIndep (Matrix.toEuclideanLin K)).comp Subtype.coe_injective, ?_⟩
    rw [eq_top_iff]
    intro v _
    rw [← sum_proj hK v, ← Finset.sum_coe_sort]
    exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ
      (Submodule.starProjection_apply_mem _ _)
  have h := length_eq_sum U hint
  have h1 : ∀ μ : S, 1 ≤ Module.length ℝ[G] (U μ).asSubmodule := by
    intro μ
    rw [Order.one_le_iff_pos, Module.length_pos_iff, Submodule.nontrivial_iff_ne_bot]
    have hne := mem_spectrum_iff.1 ((Set.Finite.mem_toFinset _).1 μ.2)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    intro hb
    exact hv0 ((Submodule.eq_bot_iff _).1 hb v hv)
  have h2 : ((spectrum ℝ K).ncard : ℕ∞) ≤ irrLength G Y := by
    rw [h, Set.ncard_eq_toFinset_card _ (finite_spectrum K)]
    calc ((finite_spectrum K).toFinset.card : ℕ∞) = ∑ _μ : S, 1 := by simp [S]
      _ ≤ _ := Finset.sum_le_sum fun μ _ => h1 μ
  exact_mod_cast h2

private theorem exists_irrLength_le_card_spectrum :
    ∃ K : Matrix Y Y ℝ, K.IsSymm ∧ (∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) ∧
      irrLength G Y ≤ (spectrum ℝ K).ncard := by
  classical
  set n := irrLength G Y with hn
  have hh : (n : ℕ∞) ≤ Order.height (⊤ : Submodule ℝ[G] (permRep G Y).asModule) := by
    rw [← Module.length_eq_height, hn, coe_irrLength]
  obtain ⟨p, -, hp⟩ := Order.exists_series_of_le_height _ hh
  -- the chain of invariant subspaces
  let V : ℕ → Submodule ℝ (EuclideanSpace ℝ Y) := fun i =>
    if h : i < p.length + 1 then
      (Subrepresentation.subrepresentationSubmoduleOrderIso.symm (p ⟨i, h⟩)).toSubmodule else ⊤
  have hVinv : ∀ i (g : G), ∀ v ∈ V i, permOp (MulAction.toPerm g) v ∈ V i := by
    intro i g v hv
    by_cases h : i < p.length + 1
    · simp only [V, dite_eq_left h] at hv ⊢
      exact (Subrepresentation.subrepresentationSubmoduleOrderIso.symm
        (p ⟨i, h⟩)).apply_mem_toSubmodule g hv
    · simp only [V, dite_eq_right h]; trivial
  have hVlt : ∀ i < n, V i < V (i + 1) := by
    intro i hi
    have h1 : i < p.length + 1 := by omega
    have h2 : i + 1 < p.length + 1 := by omega
    simp only [V, dite_eq_left h1, dite_eq_left h2]
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso.symm.lt_iff_lt.2
      (p.strictMono (show (⟨i, h1⟩ : Fin (p.length + 1)) < ⟨i + 1, h2⟩ from Nat.lt_succ_self i)))
  have hVmono : ∀ i j, i ≤ j → j ≤ n → V i ≤ V j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hVlt j (by omega)).le
  let T : EuclideanSpace ℝ Y →ₗ[ℝ] EuclideanSpace ℝ Y :=
    ∑ i ∈ Finset.range n, ((V (i + 1)).starProjection : _ →ₗ[ℝ] _)
  have hT : ∀ v, T v = ∑ i ∈ Finset.range n, (V (i + 1)).starProjection v := by
    intro v; simp [T]
  have hTs : T.IsSymmetric := by
    intro v w
    rw [hT, hT, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => Submodule.inner_starProjection_left_eq_right _ _ _
  have hproj : ∀ i (g : G) v, (V i).starProjection (permOp (MulAction.toPerm g) v)
      = permOp (MulAction.toPerm g) ((V i).starProjection v) := by
    intro i g v
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hVinv i g _ (Submodule.starProjection_apply_mem _ _)) ?_
    intro w hw
    have hinv : (MulAction.toPerm g : Equiv.Perm Y)⁻¹ = MulAction.toPerm g⁻¹ :=
      (MonoidHom.map_inv (MulAction.toPermHom G Y) g).symm
    rw [← map_sub, ← permOp_permOp_inv (MulAction.toPerm g) w, LinearIsometryEquiv.inner_map_map,
      hinv]
    exact Submodule.starProjection_inner_eq_zero _ _ (hVinv i g⁻¹ w hw)
  refine ⟨opMatrix T, opMatrix_isSymm hTs, fun g x y => ?_, ?_⟩
  · refine mem_autGroup_opMatrix (σ := MulAction.toPerm g) (fun v => ?_) x y
    rw [hT, hT, map_sum]
    exact Finset.sum_congr rfl fun i _ => hproj _ g v
  · have hmem : ∀ i < n, ((n - i : ℕ) : ℝ) ∈ spectrum ℝ (opMatrix T) := by
      intro i hi
      obtain ⟨u, hu, hu'⟩ := IsConcreteLE.exists_of_lt (hVlt i hi)
      rw [mem_spectrum_iff, eigSpace, toEuclideanLin_opMatrix]
      intro h
      set v := u - (V i).starProjection u with hv
      have hv0 : v ≠ 0 := by
        intro h0
        apply hu'
        rw [← Submodule.starProjection_eq_self_iff]
        exact (sub_eq_zero.1 h0).symm
      have hvm : v ∈ V (i + 1) := Submodule.sub_mem _ hu
        ((hVlt i hi).le (Submodule.starProjection_apply_mem _ _))
      have hvo : v ∈ (V i)ᗮ := Submodule.sub_starProjection_mem_orthogonal u
      apply hv0
      rw [← Submodule.mem_bot ℝ, ← h, End.mem_eigenspace_iff, hT]
      have : ∀ j ∈ Finset.range n, (V (j + 1)).starProjection v
          = if i ≤ j then v else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        split_ifs with hij
        · exact Submodule.starProjection_eq_self_iff.2
            (hVmono (i + 1) (j + 1) (by omega) (by omega) hvm)
        · rw [Submodule.starProjection_apply_eq_zero_iff]
          exact Submodule.orthogonal_le (hVmono (j + 1) i (by omega) (by omega)) hvo
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ]
      congr 2
      rw [show (Finset.range n).filter (fun j => i ≤ j) = Finset.Ico i n by
        ext j; simp [and_comm], Nat.card_Ico]
    have hsub : (fun i : ℕ => ((n - i : ℕ) : ℝ)) '' (Finset.range n : Set ℕ)
        ⊆ spectrum ℝ (opMatrix T) := by
      rintro _ ⟨i, hi, rfl⟩
      exact hmem i (by simpa using hi)
    have hinj : Set.InjOn (fun i : ℕ => ((n - i : ℕ) : ℝ)) (Finset.range n : Set ℕ) := by
      intro i hi j hj h
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have : n - i = n - j := Nat.cast_injective (R := ℝ) h
      omega
    calc n = ((fun i : ℕ => ((n - i : ℕ) : ℝ)) '' (Finset.range n : Set ℕ)).ncard := by
          rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]
      _ ≤ _ := Set.ncard_le_ncard hsub (finite_spectrum _)

/-- **Exact range of the visible dimension for a prescribed transitive symmetry**: over all real
symmetric `G`-invariant matrices, `v` takes exactly the values `1, …, ℓ(G,Y)`. -/
theorem range_visibleDim [MulAction.IsPretransitive G Y] (y : Y) :
    {v | ∃ K : Matrix Y Y ℝ, K.IsSymm ∧ (∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) ∧
      visibleDim K y = v} = Set.Icc 1 (irrLength G Y) := by
  have hY : Nonempty Y := ⟨y⟩
  ext v
  constructor
  · rintro ⟨K, hK, hG, rfl⟩
    rw [visibleDim_eq_card_spectrum hK hG]
    refine ⟨?_, card_spectrum_le_irrLength hK hG⟩
    rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (finite_spectrum K)]
    intro h
    have := sum_mult hK
    simp only [h, Set.toFinite_toFinset, Set.toFinset_empty, Finset.sum_empty] at this
    exact Fintype.card_ne_zero this.symm
  · rintro ⟨h1, h2⟩
    obtain ⟨K, hK, hG, hl⟩ := exists_irrLength_le_card_spectrum (G := G) (Y := Y)
    obtain ⟨K', hK', hA, hc⟩ := exists_card_spectrum_eq hK h1 (h2.trans hl)
    have hG' : ∀ (g : G) (x y : Y), K' (g • x) (g • y) = K' x y := fun g x y =>
      hA (toPerm_mem hG g) x y
    exact ⟨K', hK', hG', by rw [visibleDim_eq_card_spectrum hK' hG', hc]⟩

/-- **Orbit bound**, for any group action (transitive or not) and any invariant matrix (symmetric or
not): the vertex `y` sees at most as many dimensions as its stabiliser has orbits. -/
theorem visibleDim_le_card_orbits {K : Matrix Y Y ℝ}
    (hG : ∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) (y : Y) :
    visibleDim K y ≤ Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G y) Y) := by
  classical
  let Q := MulAction.orbitRel.Quotient (MulAction.stabilizer G y) Y
  have : Fintype Q := Fintype.ofFinite _
  let L : (Q → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.funLeft ℝ ℝ (Quotient.mk'')
  have hpow : ∀ (j : ℕ) (g : G) (a b : Y), (K ^ j) (g • a) (g • b) = (K ^ j) a b := by
    intro j g
    induction j with
    | zero => intro a b; simp [Matrix.one_apply, MulAction.injective g |>.eq_iff]
    | succ j ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (MulAction.toPerm g)]
      exact Finset.sum_congr rfl fun c _ => by
        rw [MulAction.toPerm_apply, ih, hG]
  have hle : Submodule.span ℝ (Set.range fun j : ℕ => (K ^ j) *ᵥ Pi.single y (1 : ℝ))
      ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Quotient.lift (fun a => ((K ^ j) *ᵥ Pi.single y (1 : ℝ)) a) ?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      have := hpow j g.1 b y
      rw [show g.1 • y = y from g.2] at this
      exact this
    · ext a; rfl
  calc visibleDim K y ≤ finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ finrank ℝ (Q → ℝ) := LinearMap.finrank_range_le L
    _ = Nat.card Q := by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Range

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
