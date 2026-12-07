/- GID: D5/S3/Combinatorics/SpectralGraph/LaplacianCone
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/LaplacianCone
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simple real Laplacian spectrum under coning over a graph with connected complement. -/

module

public import D5.S3.Combinatorics.SpectralGraph.TwinGraphModel
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplacian spectrum of a cone

The cone uses the universal vertex and old-vertex embedding of
`cone`. The spectral transformation is the one-vertex case of
the join formula recalled by Aguilar (arXiv:1911.06398v1, Theorem V.1).
-/

@[expose] public section

open Matrix SimpleGraph Module.End
open scoped BigOperators

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

/-- Geometric multiplicities at most one. For real symmetric matrices this
is equivalent to simple roots of the characteristic polynomial. -/
def SimpleRealSpectrum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) : Prop :=
  ∀ t : ℝ, Module.finrank ℝ (A.eigenspace t) ≤ 1

/-- For a real symmetric matrix, geometric simplicity ensures that the
characteristic polynomial splits over the reals with distinct roots. -/
theorem split_nodup_charpoly_of_simple_real_spectrum {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hs : SimpleRealSpectrum A.mulVecLin) : A.charpoly.Splits ∧ A.charpoly.roots.Nodup := by
  classical
  refine ⟨hA.splits_charpoly, ?_⟩
  rw [hA.roots_charpoly_eq_eigenvalues, Fintype.nodup_map_univ_iff_injective]
  change Function.Injective hA.eigenvalues
  intro i j hij
  let S := eigenspace A.mulVecLin (hA.eigenvalues j)
  let I := {k // hA.eigenvalues k = hA.eigenvalues j}
  let u (k : I) : S :=
    ⟨(hA.eigenvectorBasis k).ofLp,
      mem_eigenspace_iff.mpr (by
        have hk := hA.mulVec_eigenvectorBasis (k : ι)
        rw [k.property] at hk
        exact hk)⟩
  have hli : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp S.subtype
    exact (((hA.eigenvectorBasis).toBasis.map
      (WithLp.linearEquiv 2 ℝ (ι → ℝ))).linearIndependent.comp
        (Subtype.val : I → ι) Subtype.val_injective)
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp
    (hli.fintype_card_le_finrank.trans (hs _)) (⟨i, hij⟩ : I) (⟨j, rfl⟩ : I))

section Cone

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem lap_apply_univ (x : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ x) i = ∑ j : V, if G.Adj i j then x i - x j else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  simp only [← Finset.sum_filter, SimpleGraph.neighborFinset_eq_filter]

private theorem lap_sum_zero (x : V → ℝ) : ∑ i, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec (G.lapMatrix ℝ) (1 : V → ℝ) x
  rw [(G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ] at h
  simpa [dotProduct] using h

private theorem sum_zero_of_lap_eigen {t : ℝ} {x : V → ℝ}
    (ht : t ≠ 0) (h : G.lapMatrix ℝ *ᵥ x = t • x) : ∑ i, x i = 0 := by
  have hs := lap_sum_zero G x
  rw [h] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
  exact (mul_eq_zero.mp hs).resolve_left ht

private theorem mem_lap_spectrum_iff {t : ℝ} :
    t ∈ spectrum ℝ (G.lapMatrix ℝ) ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = t • x := by
  rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, he⟩
    exact hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.mpr he, hx⟩

private theorem lap_compl_add [DecidableRel Gᶜ.Adj] (x : V → ℝ) (i : V) :
    (Gᶜ.lapMatrix ℝ *ᵥ x) i + (G.lapMatrix ℝ *ᵥ x) i =
      (Fintype.card V : ℝ) * x i - ∑ j, x j := by
  rw [lap_apply_univ, lap_apply_univ, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j : V, (x i - x j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp
      · by_cases ha : G.Adj i j <;> simp [SimpleGraph.compl_adj, h, ha]
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- A connected complement excludes the order of the graph from its Laplacian
spectrum. The proof uses the complement Laplacian on the zero-sum subspace. -/
private theorem card_not_mem_lap_spectrum (hc : Gᶜ.Connected) :
    (Fintype.card V : ℝ) ∉ spectrum ℝ (G.lapMatrix ℝ) := by
  classical
  let : Nonempty V := hc.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mem_lap_spectrum_iff]
  rintro ⟨x, hx, he⟩
  have hs := sum_zero_of_lap_eigen G hn he
  have hz : Gᶜ.lapMatrix ℝ *ᵥ x = 0 := by
    ext i
    have hi := lap_compl_add G x i
    rw [he, hs] at hi
    simp only [Pi.smul_apply, smul_eq_mul, sub_zero] at hi
    exact add_right_cancel (hi.trans (zero_add _).symm)
  have hconst := (Gᶜ.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hz
  apply hx
  ext i
  have hs' : (Fintype.card V : ℝ) * x i = 0 := by
    simpa using (Finset.sum_congr (rfl : (Finset.univ : Finset V) = _) fun j _ =>
      hconst j i (hc j i)).symm.trans hs
  exact (mul_eq_zero.mp hs').resolve_left hn

variable [DecidableRel (cone G).Adj]

private abbrev apex : Fin 1 ⊕ V := Sum.inl 0

omit [DecidableRel G.Adj] in
private theorem cone_lap_apex (x : (Fin 1 ⊕ V) → ℝ) :
    ((cone G).lapMatrix ℝ *ᵥ x) apex =
      (Fintype.card V : ℝ) * x apex - ∑ j : V, x (.inr j) := by
  rw [lap_apply_univ, Fintype.sum_sum_type]
  simp [apex, Finset.sum_sub_distrib, show ∀ j : Fin 1, j = 0 from fun j => Subsingleton.elim j 0]

private theorem cone_lap_old (x : (Fin 1 ⊕ V) → ℝ) (i : V) :
    ((cone G).lapMatrix ℝ *ᵥ x) (.inr i) =
      (G.lapMatrix ℝ *ᵥ fun j => x (.inr j)) i + x (.inr i) - x apex := by
  rw [lap_apply_univ, lap_apply_univ, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one, SimpleGraph.adj_comm (cone G) (Sum.inr i) (Sum.inl _),
    cone_adj_inl_inr, ite_true, cone_adj_inr_inr, apex]
  ring

omit [DecidableRel G.Adj] in
private theorem cone_eigen_apex_zero {t : ℝ} {x : (Fin 1 ⊕ V) → ℝ}
    (ht : t ≠ 0) (htop : t ≠ (Fintype.card V : ℝ) + 1)
    (he : (cone G).lapMatrix ℝ *ᵥ x = t • x) : x apex = 0 := by
  have hs := sum_zero_of_lap_eigen (cone G) ht he
  rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hs
  have ha := congrFun he apex
  rw [cone_lap_apex] at ha
  change (Fintype.card V : ℝ) * x apex - (∑ i : V, x (.inr i)) = t * x apex at ha
  have h : ((Fintype.card V : ℝ) + 1 - t) * x apex = 0 := by
    rw [sub_mul, add_mul, one_mul, ← ha]
    linarith only [hs]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm htop))

private theorem old_eigen_of_apex_zero {t : ℝ} {x : (Fin 1 ⊕ V) → ℝ}
    (he : (cone G).lapMatrix ℝ *ᵥ x = t • x) (ha : x apex = 0) :
    G.lapMatrix ℝ *ᵥ (fun j => x (.inr j)) = (t - 1) • (fun j => x (.inr j)) := by
  ext i
  have hi := congrFun he (.inr i)
  rw [cone_lap_old G, ha] at hi
  simp only [Pi.smul_apply, smul_eq_mul, sub_zero] at hi ⊢
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq hi

omit [Fintype V] [DecidableEq V] in
private theorem cone_vec_eq_zero {x : (Fin 1 ⊕ V) → ℝ}
    (ha : x apex = 0) (ho : (fun j => x (.inr j)) = (0 : V → ℝ)) : x = 0 := by
  ext (i | j)
  · rw [show i = 0 from Subsingleton.elim _ _]
    exact ha
  · exact congrFun ho j

private theorem lap_finrank_zero [DecidableEq G.ConnectedComponent] :
    Module.finrank ℝ (eigenspace (G.lapMatrix ℝ).mulVecLin 0) =
      Fintype.card G.ConnectedComponent := by
  rw [eigenspace_zero]
  exact G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm

private theorem cone_finrank_at_order_le_one
    (hn : (Fintype.card V : ℝ) ∉ spectrum ℝ (G.lapMatrix ℝ)) :
    Module.finrank ℝ (eigenspace ((cone G).lapMatrix ℝ).mulVecLin
      ((Fintype.card V : ℝ) + 1)) ≤ 1 := by
  let S := eigenspace ((cone G).lapMatrix ℝ).mulVecLin ((Fintype.card V : ℝ) + 1)
  let eval : S →ₗ[ℝ] ℝ := (LinearMap.proj apex).comp S.subtype
  have hinj : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (x : (Fin 1 ⊕ V) → ℝ) apex = 0 at hx
    have hy := old_eigen_of_apex_zero G (mem_eigenspace_iff.mp x.property) hx
    rw [add_sub_cancel_right] at hy
    have hzero : (fun j => x.val (Sum.inr j)) = (0 : V → ℝ) := by
      by_contra h
      exact hn ((mem_lap_spectrum_iff G).mpr ⟨_, h, hy⟩)
    exact Subtype.ext (cone_vec_eq_zero hx hzero)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private theorem cone_finrank_shift_le {t : ℝ} (ht : t ≠ 0)
    (htop : t ≠ (Fintype.card V : ℝ) + 1) :
    Module.finrank ℝ (eigenspace ((cone G).lapMatrix ℝ).mulVecLin t) ≤
      Module.finrank ℝ (eigenspace (G.lapMatrix ℝ).mulVecLin (t - 1)) := by
  let S := eigenspace ((cone G).lapMatrix ℝ).mulVecLin t
  let T := eigenspace (G.lapMatrix ℝ).mulVecLin (t - 1)
  have hApex (x : S) : (x : (Fin 1 ⊕ V) → ℝ) apex = 0 :=
    cone_eigen_apex_zero G ht htop (mem_eigenspace_iff.mp x.property)
  let f : S →ₗ[ℝ] T :=
    ((LinearMap.funLeft ℝ ℝ Sum.inr).comp S.subtype).codRestrict T fun x =>
      mem_eigenspace_iff.mpr (old_eigen_of_apex_zero G
        (mem_eigenspace_iff.mp x.property) (hApex x))
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hold : (fun j => x.val (Sum.inr j)) = (0 : V → ℝ) :=
    congrArg Subtype.val hx
  exact Subtype.ext (cone_vec_eq_zero (hApex x) hold)

/-- Coning preserves a simple real Laplacian spectrum when the old complement
is connected. -/
theorem cone_simple_lap_spectrum (hc : Gᶜ.Connected)
    (hG : SimpleRealSpectrum (G.lapMatrix ℝ).mulVecLin) :
    SimpleRealSpectrum ((cone G).lapMatrix ℝ).mulVecLin := by
  classical
  intro t
  by_cases ht : t = 0
  · subst t
    rw [lap_finrank_zero (cone G)]
    let : Subsingleton (cone G).ConnectedComponent :=
      (cone_connected G).preconnected.subsingleton_connectedComponent
    exact Fintype.card_le_one_iff_subsingleton.mpr ‹_›
  by_cases htop : t = (Fintype.card V : ℝ) + 1
  · subst t
    exact cone_finrank_at_order_le_one G (card_not_mem_lap_spectrum G hc)
  exact (cone_finrank_shift_le G ht htop).trans (hG (t - 1))

end Cone

end D5.S3.Combinatorics.SpectralGraph.Aguilar
