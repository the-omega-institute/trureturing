/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso
   mirror-E: none(waiver:unbounded-finite-coordinate-domains)
   anchors: [mathlib/module/Mathlib.Data.ZMod.QuotientRing]
   utility: none
   digest: The six-class graph is support-preservingly isomorphic to the native zero-divisor graph of three finite domains. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne
import D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph

/-!
# The six-class graph of a product of three finite domains

The vertex map reconstructs a ring element from the nonzero coordinate values indexed
by its class. The graph isomorphism respects the support under the given ring equivalence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso

open SixClassSupportGraph (H)
open scoped BigOperators

noncomputable section

private abbrev Tag := Fin 3 ⊕ Fin 3

private def tagSupport : Tag → Finset (Fin 3)
  | .inl i => Finset.univ.erase i
  | .inr i => {i}

private theorem tag_nonempty_proper (t : Tag) :
    (tagSupport t).Nonempty ∧ tagSupport t ≠ Finset.univ := by
  have h : ∀ t, (tagSupport t).Nonempty ∧ tagSupport t ≠ Finset.univ := by decide
  exact h t

private theorem tag_injective : Function.Injective tagSupport := by
  change ∀ t u : Tag, tagSupport t = tagSupport u → t = u
  decide

private theorem exists_tag (s : Finset (Fin 3)) (hs : s.Nonempty) (hu : s ≠ Finset.univ) :
    ∃ t, tagSupport t = s := by
  have h : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ → ∃ t, tagSupport t = s := by
    decide
  exact h s hs hu

universe u v

variable {R : Type u} [CommRing R] {K : Fin 3 → Type v}
  [∀ i, CommRing (K i)]

variable [∀ i, Nontrivial (K i)] [∀ i, Fintype (K i)] [∀ i, NoZeroDivisors (K i)]

private def tagFiber (e : R ≃+* ∀ i, K i) (t : Tag) :
    {x : Support.Vertex R // Support.support e x.1 = tagSupport t} ≃
      (∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) :=
  Support.fiberEquiv e _ (tag_nonempty_proper t).1 (tag_nonempty_proper t).2

private def assemble (e : R ≃+* ∀ i, K i) (t : Tag)
    (values : ∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) : Support.Vertex R :=
  ((tagFiber e t).symm values).1

private theorem support_assemble (e : R ≃+* ∀ i, K i) (t : Tag)
    (values : ∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) :
    Support.support e (assemble e t values).1 = tagSupport t :=
  ((tagFiber e t).symm values).2

private abbrev weight (K : Fin 3 → Type*) [∀ i, Fintype (K i)] (i : Fin 3) :=
  Fintype.card (K i) - 1

private abbrev classSize (K : Fin 3 → Type*) [∀ i, Fintype (K i)] : Tag → ℕ
  | .inl i => (![weight K 1 * weight K 2, weight K 0 * weight K 2, weight K 0 * weight K 1] :
      Fin 3 → ℕ) i
  | .inr i => (![weight K 0, weight K 1, weight K 2] : Fin 3 → ℕ) i

private def classCoordinates (t : Tag) :
    Fin (classSize K t) ≃ (∀ i : tagSupport t, {x : K i.1 // x ≠ 0}) := by
  classical
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_pi]
  simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Finset.prod_coe_sort (tagSupport t) (weight K)]
  rcases t with i | i
  · have h₀ : tagSupport (.inl 0) = {1, 2} := by decide
    have h₁ : tagSupport (.inl 1) = {0, 2} := by decide
    have h₂ : tagSupport (.inl 2) = {0, 1} := by decide
    fin_cases i <;> simp +decide [h₀, h₁, h₂, classSize, Finset.prod_insert]
  · fin_cases i <;> simp [tagSupport, classSize]

private abbrev taggedIndex :
    SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2) ≃
      (Σ t : Tag, Fin (classSize K t)) :=
  (Equiv.sumSigmaDistrib (fun t => Fin (classSize K t))).symm

private def decode (e : R ≃+* ∀ i, K i)
    (v : SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2)) :
    Support.Vertex R :=
  let w := taggedIndex (K := K) v
  assemble e w.1 (classCoordinates w.1 w.2)

private theorem support_decode (e : R ≃+* ∀ i, K i)
    (v : SixClassSupportGraph.Vertex (weight K 0) (weight K 1) (weight K 2)) :
    Support.support e (decode e v).1 = SixClassSupportGraph.support v := by
  rcases v with ⟨i, j⟩ | ⟨i, j⟩
  · exact support_assemble e (.inl i) (classCoordinates (.inl i) j)
  · exact support_assemble e (.inr i) (classCoordinates (.inr i) j)

private theorem decode_injective (e : R ≃+* ∀ i, K i) : Function.Injective (decode e) := by
  intro u v h
  apply (taggedIndex (K := K)).injective
  unfold decode at h
  revert h
  generalize taggedIndex (K := K) u = x, taggedIndex (K := K) v = y
  rcases x with ⟨t, j⟩
  rcases y with ⟨s, k⟩
  intro h
  change assemble e t (classCoordinates t j) = assemble e s (classCoordinates s k) at h
  have ht := congrArg (fun x : Support.Vertex R => Support.support e x.1) h
  simp only [support_assemble] at ht
  obtain rfl := tag_injective ht
  have hf : (tagFiber e t).symm (classCoordinates t j) =
      (tagFiber e t).symm (classCoordinates t k) := Subtype.ext h
  have hjk := (classCoordinates (K := K) t).injective ((tagFiber e t).symm.injective hf)
  rw [hjk]

private theorem decode_surjective (e : R ≃+* ∀ i, K i) : Function.Surjective (decode e) := by
  intro x
  have hx := (Support.vertex_iff e x.1).mp x.2
  obtain ⟨t, ht⟩ := exists_tag _ hx.1 hx.2
  let y : {z : Support.Vertex R // Support.support e z.1 = tagSupport t} := ⟨x, ht.symm⟩
  let values := tagFiber e t y
  refine ⟨(taggedIndex (K := K)).symm ⟨t, (classCoordinates t).symm values⟩, ?_⟩
  unfold decode assemble
  rw [Equiv.apply_symm_apply]
  simp only [Equiv.apply_symm_apply, values, Equiv.symm_apply_apply, y]

/-- Indexing each coordinate fiber by its cardinality gives a support-preserving
isomorphism from the six-class graph to the actual nonzero zero-divisor graph. -/
theorem exists_support_preserving_iso (e : R ≃+* ∀ i, K i) :
    ∃ f : H (Fintype.card (K 0) - 1) (Fintype.card (K 1) - 1) (Fintype.card (K 2) - 1) ≃g
        Support.graph R,
      ∀ v, Support.support e (f v).1 = SixClassSupportGraph.support v := by
  let f : H (weight K 0) (weight K 1) (weight K 2) ≃g Support.graph R :=
    { toEquiv := Equiv.ofBijective (decode e) ⟨decode_injective e, decode_surjective e⟩
      map_rel_iff' := by
        intro u v
        rw [SixClassSupportGraph.adj_iff_disjoint]
        change (decode e u ≠ decode e v ∧ (decode e u).1 * (decode e v).1 = 0) ↔ _
        rw [Support.mul_eq_zero_iff e, support_decode, support_decode]
        constructor
        · exact And.right
        · intro hd
          refine ⟨?_, hd⟩
          intro huv
          have he := congrArg (fun x : Support.Vertex R => Support.support e x.1) huv
          rw [support_decode, support_decode] at he
          have hne : (SixClassSupportGraph.support u).Nonempty := by
            rcases u with ⟨i, j⟩ | ⟨i, j⟩
            · exact (tag_nonempty_proper (.inl i)).1
            · exact (tag_nonempty_proper (.inr i)).1
          obtain ⟨i, hi⟩ := hne
          exact Finset.disjoint_left.mp hd hi (he ▸ hi) }
  exact ⟨f, support_decode e⟩

end

end D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
