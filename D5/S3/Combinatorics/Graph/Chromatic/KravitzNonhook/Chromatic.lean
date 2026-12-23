/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Basic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex, mathlib/module/Mathlib.GroupTheory.Perm.DomMulAct]
   utility: none
   digest: Proper colorings at the shore count of a complete multipartite graph permute the shores. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Permutations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# The chromatic alternant of the Kravitz multipartite graph

A proper coloring with as many colors as nonempty shores is a bijection
between the shores and the colors. The chromatic polynomial is defined
directly by its sum over proper colorings.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

/-- The exponent vector associated with a function on a finite color set. -/
noncomputable def exponent (f : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

@[simp] theorem exponent_apply (f : Fin n → ℕ) (i : Fin n) : exponent f i = f i := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm f) i = f i
  rw [Equiv.apply_symm_apply]

/-- The monomial exponents of a proper coloring count the vertices of each color. -/
noncomputable def coloringExponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.Coloring (Fin n)) : Fin n →₀ ℕ :=
  open Classical in exponent fun i => (univ.filter fun v : V => c v = i).card

/-- The chromatic symmetric polynomial in `n` variables from actual proper colorings. -/
noncomputable def chromatic {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    MvPolynomial (Fin n) ℤ :=
  ∑ c : G.Coloring (Fin n), monomial (coloringExponent G c) 1

private def shoreRepresentative {shore : Fin n → ℕ} (h : ∀ i, 0 < shore i)
    (i : Fin n) : (Σ i, Fin (shore i)) :=
  ⟨i, ⟨0, h i⟩⟩

private noncomputable def shoreToColor {shore : Fin n → ℕ} (h : ∀ i, 0 < shore i)
    (c : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Coloring (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => c (shoreRepresentative h i)) <|
    Finite.injective_iff_bijective.mp fun i j he =>
      by_contra fun hne => c.valid (show (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Adj
        (shoreRepresentative h i) (shoreRepresentative h j) from hne) he

private theorem shoreToColor_apply {shore : Fin n → ℕ} (h : ∀ i, 0 < shore i)
    (c : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Coloring (Fin n)) (v : (Σ i, Fin (shore i))) :
    shoreToColor h c v.1 = c v := by
  obtain ⟨i, hi⟩ := (shoreToColor h c).surjective (c v)
  have he : i = v.1 := by
    by_contra hne
    exact c.valid (show (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Adj (shoreRepresentative h i) v from hne) hi
  rwa [he] at hi

private def colorByShore (shore : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) :
    (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v => τ.symm v.1) fun h =>
    fun he => h (τ.symm.injective he)

private noncomputable def permutationColoringEquiv {shore : Fin n → ℕ}
    (h : ∀ i, 0 < shore i) :
    Equiv.Perm (Fin n) ≃ (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Coloring (Fin n) where
  toFun := colorByShore shore
  invFun c := (shoreToColor h c).symm
  left_inv τ := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    change ((shoreToColor h (colorByShore shore τ)).symm).symm i = τ.symm i
    rfl
  right_inv c := by
    apply RelHom.ext
    intro v
    change ((shoreToColor h c).symm).symm v.1 = c v
    exact shoreToColor_apply h c v

private theorem coloringExponent_colorByShore {shore : Fin n → ℕ} (τ : Equiv.Perm (Fin n)) :
    coloringExponent (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) (colorByShore shore τ) = exponent (shore ∘ τ) := by
  classical
  ext i
  simp only [coloringExponent, exponent_apply, Function.comp_apply]
  rw [← Fintype.card_subtype]
  let e : Fin (shore (τ i)) ≃ {v : (Σ i, Fin (shore i)) // colorByShore shore τ v = i} :=
    { toFun := fun v => ⟨⟨τ i, v⟩, τ.symm_apply_apply i⟩
      invFun := fun v =>
        Fin.cast (congrArg shore ((τ.symm_apply_eq).mp v.property)) v.val.2
      left_inv := fun v => Fin.ext rfl
      right_inv := fun ⟨⟨s, v⟩, hv⟩ => by
        have hs : s = τ i := (τ.symm_apply_eq).mp hv
        subst s
        rfl }
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- The chromatic polynomial with one color per nonempty shore, indexed by the color-to-shore
permutations. Equal-sized shores are still distinct sets of vertices. -/
theorem chromatic_multipartite {shore : Fin n → ℕ} (h : ∀ i, 0 < shore i) :
    chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) n =
      ∑ τ : Equiv.Perm (Fin n), monomial (exponent (shore ∘ τ)) 1 := by
  unfold chromatic
  rw [← Equiv.sum_comp (permutationColoringEquiv h)]
  simp only [permutationColoringEquiv, Equiv.coe_fn_mk, coloringExponent_colorByShore]

/-- The number of assignments of equal-sized shores to a fixed matching exponent vector. -/
noncomputable def multiplicityFactor (shore : Fin n → ℕ) : ℕ :=
  ∏ d ∈ univ.image shore, (Fintype.card {i // shore i = d}).factorial

theorem matching_count {shore : Fin n → ℕ} (τ : Equiv.Perm (Fin n)) :
    Fintype.card {ρ : Equiv.Perm (Fin n) // shore ∘ ρ = shore ∘ τ} =
      multiplicityFactor shore := by
  classical
  rw [multiplicityFactor, ← DomMulAct.stabilizer_card']
  let e : {ρ : Equiv.Perm (Fin n) // shore ∘ ρ = shore ∘ τ} ≃
      {ρ : Equiv.Perm (Fin n) // shore ∘ ρ = shore} :=
    { toFun := fun ⟨ρ, h⟩ => ⟨τ.symm.trans ρ, funext fun i => by
        simpa using congrFun h (τ.symm i)⟩
      invFun := fun ⟨ρ, h⟩ => ⟨τ.trans ρ, funext fun i => congrFun h (τ i)⟩
      left_inv := fun ρ => Subtype.ext (Equiv.ext fun i => by simp)
      right_inv := fun ρ => Subtype.ext (Equiv.ext fun i => by simp) }
  exact Fintype.card_congr e

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
